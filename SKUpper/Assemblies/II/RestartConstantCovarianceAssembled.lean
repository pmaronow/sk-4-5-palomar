module
public import SKUpper.Assemblies.II.RestartConstantCovarianceProjection
public import SKUpper.Assemblies.II.RestartConstantCandidateFuture
public import SKUpper.Assemblies.II.RestartPhysicalEventProjection
public import SKUpper.Statements.II.MarkedLimitParts
public import SKUpper.Statements.II.RestartInnovationFiniteEventV2
public import FourPapersCommon.LocalExponentialScoreIntegral
public import FourPapersCommon.ConditionalPullback
public import QuantitativePaper.VectorCoordinateSmooth
public import QuantitativePaper.VectorTailScoreBounds
public import QuantitativePaper.VectorJointResponseSquareInterval
public import QuantitativeFollowup.AnisotropicRestartLevelContinuity
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup
open SpinGlass.Targets FourPapersCommon StochasticCalculus
open scoped BigOperators ENNReal NNReal Topology ContDiff

namespace SKUpper
namespace W.K_II_13_1_constantV2_19f1171b5101

set_option maxHeartbeats 240000

def constantEventJointState {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (u : Level × Ω) : VectorState D.N :=
  ((X.sample u.2).1.1,
    vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
      ((max a u.1 : Level) : ℝ).toNNReal (X.sample u.2).1)

def constantEventCurrent {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (selected : Configuration D.N → Bool)
    (u : Level × Ω) : Field D.N :=
  currentCovariance D selected (u.1,constantEventJointState X a u)

def constantEventTransitionArgs {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (u : Level × Level × Ω) :
    (Couplings D.N × ℝ) × Level × Level × Field D.N :=
  ((X.sample u.2.2).1.1,u.1,u.2.1,(constantEventJointState X a (u.1,u.2.2)).2)

def constantEventFuture {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (selected : Configuration D.N → Bool)
    (u : Level × Level × Ω) : Field D.N :=
  expectedCovariance D selected (constantEventTransitionArgs X a u)

private theorem measurable_clampedNativeClock (a : Level) :
    Measurable (fun q : Level => ((max a q : Level):ℝ).toNNReal) := by
  have hmax : Continuous (fun q : Level => max a q) := continuous_const.max continuous_id
  have hconv : Continuous (fun q : Level => (q:ℝ).toNNReal) :=
    continuous_real_toNNReal.comp continuous_subtype_val
  exact (hconv.comp hmax).measurable

private theorem measurable_constantEventPhysicalField {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a) :
    Measurable (fun u : Level × Ω => vectorMeasureState D.profile.val D.β (oldTime D)
      (oldTimeBound D) ((max a u.1 : Level):ℝ).toNNReal (X.sample u.2).1) := by
  let Y (q : Level) (x : Ω) : Field D.N := vectorMeasureState D.profile.val D.β
    (oldTime D) (oldTimeBound D) ((max a q : Level):ℝ).toNNReal (X.sample x).1
  change Measurable (Function.uncurry Y)
  have hc (x : Ω) : Continuous (fun q => Y q x) := by
    have hstate := continuous_vectorMeasureState D.profile.val D.β (oldTime D)
      (oldTimeBound D) (X.sample x).1
    have hmax : Continuous (fun q : Level => max a q) := continuous_const.max continuous_id
    have hconv : Continuous (fun q : Level => (q:ℝ).toNNReal) :=
      continuous_real_toNNReal.comp continuous_subtype_val
    exact hstate.comp (hconv.comp hmax)
  have hm (q : Level) : Measurable (Y q) := by
    let r := ((max a q : Level):ℝ).toNNReal
    have hNative : Measurable (vectorMeasureState (n := D.N) D.profile.val D.β (oldTime D)
        (oldTimeBound D) r) :=
      ((stronglyAdapted_vectorMeasureState D.profile.val D.β (oldTime D)
        (oldTimeBound D) r).mono ((vectorBrownianFiltration D.N).le r)).measurable
    exact hNative.comp hX.1.fst
  exact measurable_uncurry_of_continuous_of_measurable hc hm

theorem measurable_constantEventJointState {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a) :
    Measurable (constantEventJointState X a) := by
  have hOld : Measurable (fun u : Level × Ω => (X.sample u.2).1.1) :=
    hX.1.fst.fst.comp measurable_snd
  unfold constantEventJointState
  exact hOld.prodMk (measurable_constantEventPhysicalField X a hX)

theorem measurable_constantEventCurrent {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (selected : Configuration D.N → Bool) :
    Measurable (constantEventCurrent X a selected) := by
  have hArg : Measurable (fun u : Level × Ω => (u.1,constantEventJointState X a u)) :=
    measurable_fst.prodMk (measurable_constantEventJointState X a hX)
  exact (measurable_currentCovariance D hMarked hn hρ selected).comp hArg

theorem measurable_constantEventFuture {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (selected : Configuration D.N → Bool) :
    Measurable (constantEventFuture X a selected) := by
  have hPair : Measurable (fun u : Level × Level × Ω => (u.1,u.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hY : Measurable (fun u : Level × Level × Ω => (constantEventJointState X a (u.1,u.2.2)).2) :=
    (measurable_constantEventJointState X a hX).snd.comp hPair
  have hOld : Measurable (fun u : Level × Level × Ω => (X.sample u.2.2).1.1) :=
    hX.1.fst.fst.comp measurable_snd.snd
  have hArgs : Measurable (constantEventTransitionArgs X a) :=
    hOld.prodMk (measurable_fst.prodMk (measurable_snd.fst.prodMk hY))
  exact (measurable_expectedCovariance D hMarked hn hρ selected).comp hArgs

theorem norm_constantEventFuture_le {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level)
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (selected : Configuration D.N → Bool) (u : Level × Level × Ω) (i : Fin D.N) :
    ‖constantEventFuture X a selected u i‖ ≤ 2 := by
  let A := constantEventTransitionArgs X a u
  let K := pinRestartTransition D A.1 A.2.1 A.2.2.1 A.2.2.2
  let : IsProbabilityMeasure K := isProbabilityMeasure_pinRestartTransition hMarked D hn hρ _ _ _ _
  exact (norm_integral_le_of_norm_le_const (μ := K)
    (.of_forall fun y => norm_pinEventCovariance_le D hMarked hn hρ selected i (A.2.2.1,A.1,y))).trans_eq
    (by rw [probReal_univ,mul_one])

theorem constantEventCurrent_version {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (hq : a ≤ q) (hX : X.IsCompatible a)
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (hF : ∀ r, F r = X.past a (max a r)) (selected : Configuration D.N → Bool) (i : Fin D.N) :
    (fun x => constantEventCurrent X a selected (q,x) i) =ᵐ[(X.law : Measure Ω)]
      X.eventCovariance a q (fun _ => selected) i := by
  simpa only [constantEventCurrent,constantEventJointState,max_eq_right hq,vectorMeasureJointState] using
    ae_eq_currentCovariance X a q hq hX hMarked hn hρ F hF selected i

theorem constantEventFuture_version {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q r : Level) (hq : a ≤ q) (hqr : q < r) (hX : X.IsCompatible a)
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (hF : ∀ r, F r = X.past a (max a r)) (selected : Configuration D.N → Bool) (i : Fin D.N) :
    (fun x => constantEventFuture X a selected (q,r,x) i) =ᵐ[(X.law : Measure Ω)]
      X.project a q (X.eventCovariance a r (fun _ => selected) i) := by
  simpa only [constantEventFuture,constantEventTransitionArgs,constantEventJointState,max_eq_right hq] using
    ae_eq_expectedCovariance X a q r hq hqr hX hMarked hn hρ F hF selected i

end W.K_II_13_1_constantV2_19f1171b5101
end SKUpper
