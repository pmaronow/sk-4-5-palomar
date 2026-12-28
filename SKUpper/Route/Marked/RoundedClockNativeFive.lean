module
public import SKUpper.Route.Marked.NativeHeatReceiver
public import SKUpper.Route.Marked.NativeDefectPrice
public import SKUpper.Route.Marked.NativeObservationIntegrability
public import SKUpper.MarkedAdapters.ClockRoundedChoiceInvariantV5
import all SKUpper.MarkedAdapters.ClockRoundedChoiceInvariantV5
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.Marked.ClockRetained
open scoped BigOperators Classical

namespace SKUpper.Route.MarkedHeat

open private clockIndependentValue_eqV5 from SKUpper.MarkedAdapters.ClockRoundedChoiceInvariantV5
open private sourceMesh_tree_eq from SKUpper.MarkedAdapters.RetainedFiveGaussianV4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

def roundedClockIndependentPair (D : Trial) {k : ℕ} (H : HistoryTree k) (j : ℕ)
    (R : CascadeRow ((D.N-1)+2)) (color : Fin 2) : ℝ :=
  let E := roundedTrialV5 D (sourceMesh H.original) j
  ∫ w, extendedMean D (freeQuantile E w) * rowTestValue D R
    (independentPairTreeV4 (freeQuantile E w))
    (fun σ => sourceProbeFeature D color (σ 0) * sourceProbeFeature D color (σ 1)) ∂freeRanks D.s

theorem roundedClockIndependentSlot_eq_native (D : Trial) (X : RawTreeTest D)
    (A : AddressedSource D X.history) (hA : CanonicalAppendGeometry A) (j : ℕ)
    (R₀ : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow ((sourceMesh X.history.original).row R₀ j))
    (color : Fin 2) :
    let M := sourceMesh X.history.original
    let R := M.row R₀ j
    let F := clockSlots X A color (extendedMean D ∘ M.round j) (roundedValue R₀ M j)
    (∫ w, F.independent w ∂freeRanks D.s) =
      rowTestValue D R X.history.original X.test * roundedClockIndependentPair D X.history j R color := by
  intro M R F
  unfold roundedClockIndependentPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1-D.s))] with w hw
  have hp := clockIndependentValue_eqV5 D A hA R hR color M j hw
  have hq := freeQuantile_retained_original D X.history j w ⟨hw.1,hw.2.le⟩
  change (rowTestValue D R (M.tree X.history.original j) X.test) *
    (pairWeight (A.independent w).original 0 1 (extendedMean D ∘ M.round j) *
      rowTestValue D R (M.tree (A.independent w).original j)
        (rawIndependentTest D (A.independent w) (pairSpins D color)).test) = _
  rw [sourceMesh_tree_eq X.history.original,hp, hq]
  simp only [pairSpins,sourcePairTest,mul_one,M]

theorem roundedClockRankEvaluation_eq_nativeFive_add_independent (D : Trial) (X : RawTreeTest D)
    (hk : 0 < X.arity) (A : AddressedSource D X.history) (hA : CanonicalAppendGeometry A)
    (j : ℕ) (R₀ : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow ((sourceMesh X.history.original).row R₀ j))
    (color : Fin 2) (B : AddressedSource (roundedTrialV5 D (sourceMesh X.history.original) j) X.history)
    (hB : CanonicalAppendGeometry B) :
    let M := sourceMesh X.history.original
    let R := M.row R₀ j
    let E := roundedTrialV5 D M j
    let F := clockSlots X A color (extendedMean D ∘ M.round j) (roundedValue R₀ M j)
    clockRankEvaluation D X.history.skeleton (fun q => cdf E (M.round j q)) (M.round j) F =
      nativeFiveSum E B (clockGraftValue D R X.test color) +
        D.s * (rowTestValue D R X.history.original X.test * roundedClockIndependentPair D X.history j R color) := by
  intro M R E F
  let H := X.history
  let T := H.skeleton
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let pay := clockGraftValue D R X.test color (H := H)
  let obs := fun (q : Level) (y : (Fin X.arity ⊕ Bool) → SourceSpin D) =>
    (X.test (y ∘ Sum.inl) *
      (sourceProbeFeature D color (y (.inr false)) * sourceProbeFeature D color (y (.inr true)))) *
      extendedMean D q
  let meshPay (C : AddressedAppend H) := graftMeetObservation D R C (M.tree C.after.original j) obs
  have hObserve (C : AddressedAppend H) : pay C = graftMeetObservation D R C C.after.original obs :=
    clockGraftValue_eq_observation D R X.test color C
  have hMesh (C : AddressedAppend H) :
      pairWeight C.after.original C.first C.second (extendedMean D ∘ M.round j) *
        roundedValue R₀ M j (X.insert C (pairSpins D color)) = meshPay C := by
    dsimp only [meshPay,graftMeetObservation,labeledGraftObservation,roundedValue,RawTreeTest.insert,rowTestValue]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun z => by
      let σ : Fin C.arity → SourceSpin D :=
        fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (C.after.original.labels i) z.2
      let V := sourceProbeFeature D color
      let p := X.test (σ ∘ C.keep.spin)
      let a := V (σ C.first)
      let b := V (σ C.second)
      let w := extendedMean D (M.round j
        (meetLevel C.after.original.level (C.after.original.labels C.first) (C.after.original.labels C.second)))
      change w * (p * (a * b * 1)) = (p * (a * b)) * w
      ring
  have hRows := fiveNativeObservations D H j R hR A hA B hB obs
  simp_rw [← hObserve] at hRows
  have hInt : NativePayIntegrable B pay := by
    rw [funext hObserve]
    exact nativePayIntegrable_graftMeetObservation D M j H hk R hR B hB obs
  have hω : addressRankMeasure E T = ω := retained_addressRankMeasure_eq D H j
  have hν : freeRanks E.s = ν := rfl
  let _ : IsFiniteMeasure ω := finite_addressRankMeasure D T
  let _ : IsFiniteMeasure ν := SKUpper.Marked.freeRanks_finite D
  have la : ∀ᵐ a ∂ω, legalChoice D T a := (addressRankMeasureLaw D _ _ T hk).2.1
  have wa : ∀ᵐ w ∂ν, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
  have old (i l : Fin X.arity) :
      (if i = l then 0 else F.oldPair i l) =
      (if ne : i ≠ l then pay (B.oldPair i l ne) else 0) := by
    by_cases ne : i ≠ l
    · simp only [ite_eq_right ne,dite_eq_left ne,F,clockSlots,hMesh]
      exact hRows.1 i l ne
    · simp [not_not.mp ne]
  have fresh (i : Fin X.arity) :
      (∫ a, F.oldFresh i a ∂ω) = ∫ a, pay (B.oldFresh i a) ∂ω := by
    apply integral_congr_ae
    filter_upwards [la] with a ha
    change _ * _ = _
    rw [hMesh]
    exact hRows.2.1 i a ha
  have separate : (∫ a, ∫ b, F.separate a b ∂ω ∂ω) =
      ∫ z, pay (B.separate z.1 z.2) ∂ω.prod ω := by
    have hi := hInt.separate
    rw [hω] at hi
    rw [integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards [la] with a ha
    apply integral_congr_ae
    filter_upwards [la] with b hb
    change _ * _ = _
    rw [hMesh]
    exact hRows.2.2.1 a b ha hb
  have same : (∫ a, cdf E (M.round j (choiceAddress D T a).2) * F.same a ∂ω) =
      ∫ a, cdf E (choiceAddress E T a).2 * pay (B.same a) ∂ω := by
    apply integral_congr_ae
    filter_upwards [la] with a ha
    have ha' := congrArg Prod.snd (addressChoice_retained D H j a ha)
    change M.round j (choiceAddress D T a).2 = (choiceAddress E T a).2 at ha'
    change cdf E (M.round j (choiceAddress D T a).2) * (_ * _) = _
    rw [ha',hMesh]
    exact congrArg (cdf E (choiceAddress E T a).2 * ·) (hRows.2.2.2.1 a ha)
  have branch : (∫ a, ∫ w in {w | M.round j (choiceAddress D T a).2 < M.round j (freeQuantile D w)},
      F.branch a w ∂ν ∂ω) = ∫ z, (if (choiceAddress E T z.1).2 < freeQuantile E z.2
        then pay (B.branch z.1 z.2) else 0) ∂ω.prod ν := by
    have hi := hInt.future
    rw [hω,hν] at hi
    let branchPay (z : AddressChoice H.vertices × ℝ) :=
      if (choiceAddress E T z.1).2 < freeQuantile E z.2 then pay (B.branch z.1 z.2) else 0
    change _ = ∫ z, branchPay z ∂ω.prod ν
    rw [integral_prod branchPay hi]
    apply integral_congr_ae
    filter_upwards [la] with a ha
    let s : Set ℝ := {w | M.round j (choiceAddress D T a).2 < M.round j (freeQuantile D w)}
    have hs : MeasurableSet s := measurableSet_lt measurable_const
      ((M.measurable j).comp (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s))
    change (∫ w in s, F.branch a w ∂ν) = ∫ w, branchPay (a,w) ∂ν
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [wa] with w hw
    have ha' := congrArg Prod.snd (addressChoice_retained D H j a ha)
    change M.round j (choiceAddress D T a).2 = (choiceAddress E T a).2 at ha'
    have hq := freeQuantile_retained_original D H j w ⟨hw.1,hw.2.le⟩
    unfold branchPay
    dsimp only
    rw [← ha', hq]
    by_cases h : M.round j (choiceAddress D T a).2 < M.round j (freeQuantile D w)
    · rw [Set.indicator_of_mem (show w ∈ s from h),ite_eq_left h]
      change _ * _ = _
      rw [hMesh]
      exact hRows.2.2.2.2 a w ha hw h
    · rw [Set.indicator_of_notMem (show w ∉ s from h),ite_eq_right h]
  have independent := roundedClockIndependentSlot_eq_native D X A hA j R₀ hR color
  change (∫ w, F.independent w ∂ν) = _ at independent
  unfold clockRankEvaluation nativeFiveSum
  change (∑ i, ∑ l, if i = l then 0 else F.oldPair i l) -
      2 * (∑ i, ∫ a, F.oldFresh i a ∂ω) + (∫ a, ∫ b, F.separate a b ∂ω ∂ω) +
      (∫ a, cdf E (M.round j (choiceAddress D T a).2) * F.same a ∂ω) +
      (∫ a, ∫ w in {w | M.round j (choiceAddress D T a).2 < M.round j (freeQuantile D w)},
        F.branch a w ∂ν ∂ω) + D.s * (∫ w, F.independent w ∂ν) = _
  rw [hω,hν,separate,same,branch,independent]
  simp_rw [old,fresh]
  rfl

theorem roundedClockScore_eq_nativeFive_add_independent (D : Trial) (ζ : SourceParameters)
    (color : Fin 2) (X : RawTreeTest D) (hk : 0 < X.arity)
    (A : AddressedSource D X.history) (hA : CanonicalAppendGeometry A) (j : ℕ) (x : ℝ)
    (hr : AdmissibleRow ((sourceMesh X.history.original).row (clock.row D ζ color x) j)) :
    let H := X.history
    let M := sourceMesh H.original
    let R := M.row (clock.row D ζ color x) j
    let E := roundedTrialV5 D M j
    roundedClockScoreV5 ζ color X A j x =
      -(incidentVariance D / 2) *
        (nativeFiveSum E (gridSource D H j) (clockGraftValue D R X.test color) +
          D.s * (rowTestValue D R H.original X.test * roundedClockIndependentPair D H j R color)) :=
  congrArg (-(incidentVariance D / 2) * ·)
    (roundedClockRankEvaluation_eq_nativeFive_add_independent D X hk A hA j (clock.row D ζ color x)
      hr color (gridSource D X.history j) (gridSource_geometry D X.history j))

end SKUpper.Route.MarkedHeat
