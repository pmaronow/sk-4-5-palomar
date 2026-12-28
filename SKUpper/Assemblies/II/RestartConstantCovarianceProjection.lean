module
public import SKUpper.Assemblies.II.RestartConstantCovarianceAtState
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

def currentCovariance (D : Trial) (s : Configuration D.N → Bool)
    (u : Level × VectorState D.N) : Field D.N :=
  WithLp.toLp 2 (fun i => pinEventCovariance D s i u)

def expectedCovariance (D : Trial) (s : Configuration D.N → Bool)
    (u : (Couplings D.N × ℝ) × Level × Level × Field D.N) : Field D.N :=
  WithLp.toLp 2 (fun i => restartFieldMean D (pinEventCovariance D s i) u)

theorem measurable_currentCovariance (D : Trial)
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (s : Configuration D.N → Bool) : Measurable (currentCovariance D s) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i =>
    measurable_pinEventCovariance D hMarked hn hρ s i)

theorem measurable_expectedCovariance (D : Trial)
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (s : Configuration D.N → Bool) : Measurable (expectedCovariance D s) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i =>
    measurable_restartFieldMean hMarked D hn hρ _ (measurable_pinEventCovariance D hMarked hn hρ s i))

set_option maxHeartbeats 160000 in
theorem ae_eq_currentCovariance {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (hq : a ≤ q) (hX : X.IsCompatible a)
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (hF : ∀ r, F r = X.past a (max a r)) (s : Configuration D.N → Bool) (i : Fin D.N) :
    (fun x => currentCovariance D s (q, vectorMeasureJointState D.profile.val D.β (oldTime D)
      (oldTimeBound D) (q : ℝ).toNNReal (X.sample x).1) i)
      =ᵐ[(X.law : Measure Ω)] X.eventCovariance a q (fun _ => s) i := by
  let d (σ : Configuration D.N) : ℝ := if s σ then 1 else 0
  let v (σ : Configuration D.N) := Paper.spinSign (σ i) / Real.sqrt D.N
  have hh := fun d => physicalRestartSpinMean_project X a hX hρ d q hq
  filter_upwards [hh (d*v), hh d, hh v] with x h1 h2 h3
  change physicalRestartSpinMean D (d*v) q (X.sample x) -
    physicalRestartSpinMean D d q (X.sample x) * physicalRestartSpinMean D v q (X.sample x) = _
  rw [h1,h2,h3]
  rfl

private theorem compatibleProject_congr_ae {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (f g : Ω → ℝ)
    (h : f =ᵐ[(X.law : Measure Ω)] g) :
    X.project a q f =ᵐ[(X.law : Measure Ω)] X.project a q g := by
  let P := (X.law : Measure Ω)
  let μ : Measure (NullMeasurableSpace Ω P) := P.completion
  have h' : ∀ᵐ x ∂μ, f x = g x := by
    filter_upwards [h] with x hx
    exact hx
  have h'' := condExp_congr_ae (m := X.past a q) (μ := μ) h'
  change ∀ᵐ x ∂P, μ[f | X.past a q] x = μ[g | X.past a q] x
  filter_upwards [h''] with x hx
  exact hx

theorem expectedCovariance_apply (D : Trial) (s : Configuration D.N → Bool)
    (u : (Couplings D.N × ℝ) × Level × Level × Field D.N) (i : Fin D.N) :
    expectedCovariance D s u i = restartFieldMean D (pinEventCovariance D s i) u := by
  unfold expectedCovariance
  rfl

def pinCovarianceAtState {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (r : Level) (s : Configuration D.N → Bool) (i : Fin D.N) (x : Ω) : ℝ :=
  pinEventCovariance D s i (r,vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (r:ℝ).toNNReal (X.sample x).1)

def pinCovarianceRestart {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (q r : Level) (s : Configuration D.N → Bool) (i : Fin D.N) (x : Ω) : ℝ :=
  restartFieldMean D (fun z => pinEventCovariance D s i (r,z.2))
    ((X.sample x).1.1,q,r,(vectorMeasureJointState D.profile.val D.β (oldTime D)
      (oldTimeBound D) (q:ℝ).toNNReal (X.sample x).1).2)

private theorem restartFieldMean_forget_label (D : Trial) (f : Level × VectorState D.N → ℝ)
    (p : Couplings D.N × ℝ) (q r : Level) (x : Field D.N) :
    restartFieldMean D (fun z => f (r,z.2)) (p,q,r,x) = restartFieldMean D f (p,q,r,x) := by
  rfl

set_option maxHeartbeats 150000 in
theorem ae_eq_pinCovarianceRestart {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q r : Level) (hq : a ≤ q) (hqr : q ≤ r)
    (hX : X.IsCompatible a) (hMarked : MarkedLimitShiftedStartingStateStatement)
    (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (hF : ∀ r, F r = X.past a (max a r)) (s : Configuration D.N → Bool) (i : Fin D.N) :
    X.project a q (pinCovarianceAtState X r s i) =ᵐ[(X.law : Measure Ω)]
      pinCovarianceRestart X q r s i := by
  let f (z : VectorState D.N) := pinEventCovariance D s i (r,z)
  have hArg : Measurable (fun z : VectorState D.N => (r,z)) := measurable_const.prodMk measurable_id
  have hf : Measurable f := (measurable_pinEventCovariance D hMarked hn hρ s i).comp hArg
  have h := condExp_pinRestartTransition hMarked hn hρ X a q r hq hqr hX F hF f hf
    (continuous_pinEventCovariance_field D hρ s i r) 2
    (fun z => norm_pinEventCovariance_le D hMarked hn hρ s i (r,z))
  unfold pinCovarianceAtState pinCovarianceRestart
  exact h

set_option maxHeartbeats 180000 in
theorem ae_eq_expectedCovariance {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q r : Level) (hq : a ≤ q) (hqr : q < r)
    (hX : X.IsCompatible a) (hMarked : MarkedLimitShiftedStartingStateStatement)
    (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (hF : ∀ r, F r = X.past a (max a r)) (s : Configuration D.N → Bool) (i : Fin D.N) :
    (fun x => expectedCovariance D s ((X.sample x).1.1, q, r,
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (q : ℝ).toNNReal (X.sample x).1) i)
      =ᵐ[(X.law : Measure Ω)] X.project a q (X.eventCovariance a r (fun _ => s) i) := by
  have he : (fun x => expectedCovariance D s ((X.sample x).1.1,q,r,
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (q:ℝ).toNNReal (X.sample x).1) i) = pinCovarianceRestart X q r s i := by
    funext x
    unfold pinCovarianceRestart
    rw [expectedCovariance_apply, restartFieldMean_forget_label]
    rfl
  rw [he]
  have hc : pinCovarianceAtState X r s i =ᵐ[(X.law : Measure Ω)]
      X.eventCovariance a r (fun _ => s) i :=
    ae_eq_currentCovariance X a r (hq.trans hqr.le) hX hMarked hn hρ F hF s i
  exact (ae_eq_pinCovarianceRestart X a q r hq hqr.le hX hMarked hn hρ F hF s i).symm.trans
    (compatibleProject_congr_ae X a q _ _ hc)

end W.K_II_13_1_constantV2_19f1171b5101
end SKUpper
