module
public import SKUpper.Route.TaggedTiedFourPairContinuation
public import SKUpper.Assemblies.III.ScalarColumnFlowBasics
import SKUpper.Marked.ComparisonJetMass
import QuantitativeFollowup.ScalarFutureContinuity
import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKUpper.Route

open TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

private theorem orderedSquare_eq_pair (D : Trial) (a b : Level) (hab : a ≤ b) (x : ℝ) :
    scalarFutureSquareExtended (Real.sqrt (scalarSpeed D)) (imageProfile D) a b x =
      tiedFourPairContinuation D a b x := by
  rw [scalarFutureSquareExtended_eq _ _ _ _ hab,tiedFourPairContinuation,
    scalarColumnTransition_eq_pinned D a b hab]
  rfl

private theorem pair_reversed_eq_zero (D : Trial) (a b : Level) (h : ¬ a ≤ b) (x : ℝ) :
    tiedFourPairContinuation D a b x = 0 := by
  have h' : ¬ (a : ℝ) ≤ (b : ℝ) := h
  unfold tiedFourPairContinuation scalarColumnTransition
  simp only [projIcc_val,dite_eq_right h']

theorem tiedFourPairContinuation_joint_measurable (D : Trial) (a : Level) :
    Measurable (fun z : Level × ℝ => tiedFourPairContinuation D a z.1 z.2) := by
  let β := Real.sqrt (scalarSpeed D)
  let E (z : Level × ℝ) := scalarFutureSquareExtended β (imageProfile D) a z.1 z.2
  let S : Set (Level × ℝ) := {z | a ≤ z.1}
  have harg : Continuous (fun z : Level × ℝ => (imageProfile D,a,z.1,z.2) : _ → ScalarFutureParameters) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  have hE : Measurable E := ((continuous_scalarFutureSquareExtended β).comp harg).measurable
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_fst
  have he : (fun z : Level × ℝ => tiedFourPairContinuation D a z.1 z.2) = S.indicator E := by
    funext z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact (orderedSquare_eq_pair D a z.1 hz z.2).symm
    · rw [indicator_of_notMem hz]
      exact pair_reversed_eq_zero D a z.1 hz z.2
  rw [he]
  exact hE.indicator hS

private theorem tiedFour_integral_pairSlope {α : Type*} [MeasurableSpace α]
    (D : Trial) (geometry : VarianceClockGeometry D) (ν : Measure α) [IsFiniteMeasure ν]
    (a : Level) (q : α → Level) (hq : Measurable q) (hord : ∀ᵐ w ∂ν, a ≤ q w) (x : ℝ) :
    HasDerivAt (fun y => ∫ w, tiedFourPairContinuation D a (q w) y ∂ν)
      (∫ w, deriv (tiedFourPairContinuation D a (q w)) x ∂ν) x := by
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let F := fun (y : ℝ) (w : α) => scalarFutureSquareExtended β μ a (q w) y
  let G := fun (y : ℝ) (w : α) => scalarFutureSquareDerivativeExtended β μ a (q w) y
  have hβ : β ≠ 0 := (Real.sqrt_pos.2 geometry.2.2.1).ne'
  have arg (y : ℝ) : Continuous (fun z : Level => (μ,a,z,y) : _ → ScalarFutureParameters) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hFm (y : ℝ) : Measurable (F y) :=
    ((continuous_scalarFutureSquareExtended β).comp (arg y)).measurable.comp hq
  have hGm : Measurable (G x) :=
    ((continuous_scalarFutureSquareDerivativeExtended β hβ).comp (arg x)).measurable.comp hq
  have hFint : Integrable (F x) ν := by
    refine (integrable_const (1 : ℝ)).mono' (hFm x).aestronglyMeasurable ?_
    filter_upwards [hord] with w hw
    rw [show F x w = scalarFutureSquareExtended β μ a (q w) x from rfl,
      scalarFutureSquareExtended_eq β μ a (q w) hw]
    apply norm_scalarTransitionExpectation_le
    intro y
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (Paper.norm_parisiGradient_le_one β μ _)
  have hGbound : ∀ᵐ w ∂ν, ∀ y ∈ (Set.univ : Set ℝ), ‖G y w‖ ≤ 2 * Real.exp (β ^ 2) := by
    filter_upwards [hord] with w hw
    intro y _
    rw [show G y w = scalarFutureSquareDerivativeExtended β μ a (q w) y from rfl,
      scalarFutureSquareDerivativeExtended_eq β μ a (q w) hw]
    exact norm_scalarFutureSquareDerivative_le β μ a (q w) hw y
  have hdiff : ∀ᵐ w ∂ν, ∀ y ∈ (Set.univ : Set ℝ), HasDerivAt (fun z => F z w) (G y w) y := by
    filter_upwards [hord] with w hw
    intro y _
    change HasDerivAt (scalarFutureSquareExtended β μ a (q w))
      (scalarFutureSquareDerivativeExtended β μ a (q w) y) y
    rw [funext (scalarFutureSquareExtended_eq β μ a (q w) hw),
      scalarFutureSquareDerivativeExtended_eq β μ a (q w) hw]
    exact hasDerivAt_scalarFutureSquare β hβ μ a (q w) hw y
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => 2 * Real.exp (β ^ 2)) (s := Set.univ)
    (by simp) (.of_forall fun y => (hFm y).aestronglyMeasurable) hFint
    hGm.aestronglyMeasurable hGbound (integrable_const _) hdiff).2
  have he : (fun y => ∫ w, F y w ∂ν) = fun y => ∫ w, tiedFourPairContinuation D a (q w) y ∂ν := by
    funext y
    apply integral_congr_ae
    exact hord.mono fun w hw => orderedSquare_eq_pair D a (q w) hw y
  have he' : (∫ w, G x w ∂ν) = ∫ w, deriv (tiedFourPairContinuation D a (q w)) x ∂ν := by
    apply integral_congr_ae
    filter_upwards [hdiff,hord] with w hwDiff hw
    have same : (fun y => F y w) = tiedFourPairContinuation D a (q w) :=
      funext fun y => orderedSquare_eq_pair D a (q w) hw y
    have hlocal := hwDiff x (by simp)
    rw [same] at hlocal
    exact hlocal.deriv.symm
  rwa [← he,← he']

theorem tiedFour_testedChildOnRanks_hasDerivAt {D : Trial} (geometry : VarianceClockGeometry D)
    (p : Level) (x : ℝ) :
    let a := varianceMap D p
    HasDerivAt (testedChildOnRanks D p)
      (-∫ w in {w | p < freeQuantile D w},
        deriv (tiedFourPairContinuation D a (varianceMap D (freeQuantile D w))) x ∂freeRanks D.s) x := by
  intro a
  let W := {w | p < freeQuantile D w}
  let ν := (freeRanks D.s).restrict W
  let q := varianceMap D ∘ freeQuantile D
  let _ : IsFiniteMeasure (freeRanks D.s) := Marked.freeRanks_finite D
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((freeRanks D.s).restrict W))
  have mono := geometry.2.2.2.2.1.monotone
  have hq : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  have hord : ∀ᵐ w ∂ν, a ≤ q w :=
    (ae_restrict_mem (hq measurableSet_Ioi)).mono fun _ hw => mono hw.le
  exact (tiedFour_integral_pairSlope D geometry ν a q (mono.measurable.comp hq) hord x).const_sub 1

theorem tiedFour_diff_freeTail {D : Trial} (geometry : VarianceClockGeometry D)
    (p : Level) (x : ℝ) :
    let a := varianceMap D p
    HasDerivAt
      (fun y => ∫ t in Ioi p, tiedFourPairContinuation D a (varianceMap D t) y ∂freeMeasure D)
      (∫ t in Ioi p, deriv (tiedFourPairContinuation D a (varianceMap D t)) x ∂freeMeasure D) x := by
  intro a
  let ν := (freeMeasure D).restrict (Ioi p)
  let _ : IsFiniteMeasure (freeMeasure D) := by
    change IsFiniteMeasure (parisiFreeMeasure D.profile.val D.s)
    infer_instance
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((freeMeasure D).restrict (Ioi p)))
  have mono := geometry.2.2.2.2.1.monotone
  exact tiedFour_integral_pairSlope D geometry ν a (varianceMap D) mono.measurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hw => mono hw.le) x

end SKUpper.Route
