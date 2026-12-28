module
public import SKUpper.Route.TaggedMixedChildSections
public import SKUpper.Route.TaggedSingleChildGradientCorrection
import all SKUpper.Route.TaggedMixedChildNative
import SKUpper.MarkedAdapters.RoundedRankGeometryV4

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped BigOperators Classical

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def singleChildRankPair {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (child : Fin (v+1))
    (j : Fin k) (g : Couplings 1) (x : Fin 1 → ℝ) (b : AddressChoice v) : ℝ :=
  let a := choiceAddress D T b
  if onAncestry T child a.1 then taggedMixedChildMeetValue D g (T.level (T.parent child)) x
    (addressMeet T a (T.terminal j,1)) else 0

theorem singleChildRankPair_eq_future {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ}
    (T : MarkedSkeleton v k) (child : Fin (v+1)) (hChild : child ≠ 0) (j : Fin k)
    (hJ : onAncestry T child (T.terminal j))
    (hOnly : ∀ l : Fin k, l ≠ j → ¬onAncestry T child (T.terminal l))
    (g : Couplings 1) (x : Fin 1 → ℝ) :
    let p := T.level (T.parent child)
    (∫ b, singleChildRankPair D T child j g x b ∂addressRankMeasure D T) =
      ∫ t in Ioi p, taggedScalarPairFrom (responseScalarRow D) g (varianceMap D p) (varianceMap D t) x ∂freeMeasure D := by
  dsimp only
  have h := taggedNativeRetainedChildRank hρ T child hChild j hJ g x
  have hold (i : Fin k) : (if i = j then (1 : ℝ) else if onAncestry T child (T.terminal i) then
      taggedMixedChildMeetValue D g (T.level (T.parent child)) x
        (addressMeet T (T.terminal i,1) (T.terminal j,1)) else 0) = if i = j then 1 else 0 := by
    by_cases hi : i = j
    · simp [hi]
    · simp [hi,hOnly i hi]
  dsimp only at h
  simp_rw [hold] at h
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  change 1 - (∫ b, singleChildRankPair D T child j g x b ∂addressRankMeasure D T) = _ at h
  linarith only [h]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 400000 in
private theorem singleChildAddressMeet_measurable (D : Trial) {v k : ℕ}
    (T : MarkedSkeleton v k) (j : Fin k) :
    Measurable (fun b : AddressChoice v => addressMeet T (choiceAddress D T b) (T.terminal j,1)) := by
  let input : AddressChoice v → TreeAddress v × TreeAddress v :=
    fun b => (choiceAddress D T b, (T.terminal j, (1 : Level)))
  have hi : Measurable input := (measurable_choiceAddress D T).prodMk measurable_const
  change Measurable (Function.uncurry (addressMeet T) ∘ input)
  exact (Marked.FiveScore.measurable_addressMeetV4 T).comp hi

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 400000 in

theorem singleChildRankPair_measurable_joint {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ}
    (T : MarkedSkeleton v k) (child : Fin (v+1)) (j : Fin k) (g : Couplings 1) :
    Measurable (fun z : (Fin 1 → ℝ) × AddressChoice v => singleChildRankPair D T child j g z.1 z.2) := by
  let Y := (Fin 1 → ℝ) × AddressChoice v
  let h := fun z : Y => (choiceAddress D T z.2).1
  let mt : AddressChoice v → Level := fun b => addressMeet T (choiceAddress D T b) (T.terminal j,1)
  have hm : Measurable mt := singleChildAddressMeet_measurable D T j
  let input : Y → (Fin 1 → ℝ) × Level := fun z => (z.1, mt z.2)
  have hInput : Measurable input := measurable_fst.prodMk (hm.comp measurable_snd)
  have hH : Measurable h := (measurable_choiceAddress D T).fst.comp measurable_snd
  have hAnc : MeasurableSet {i : Fin (v+1) | onAncestry T child i} := (Set.to_countable _).measurableSet
  have hSet : MeasurableSet (h ⁻¹' {i : Fin (v+1) | onAncestry T child i}) := hH hAnc
  have hPay := (taggedMixedChildMeetValue_measurable_joint hρ g (T.level (T.parent child))).comp hInput
  unfold singleChildRankPair
  dsimp only
  exact Measurable.ite hSet hPay measurable_const

theorem singleChildRankPair_abs_le_one {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ}
    (T : MarkedSkeleton v k) (child : Fin (v+1)) (j : Fin k) (g : Couplings 1)
    (x : Fin 1 → ℝ) (b : AddressChoice v) : |singleChildRankPair D T child j g x b| ≤ 1 := by
  change |if onAncestry T child (choiceAddress D T b).1 then
    taggedMixedChildMeetValue D g (T.level (T.parent child)) x
      (addressMeet T (choiceAddress D T b) (T.terminal j,1)) else 0| ≤ 1
  by_cases hb : onAncestry T child (choiceAddress D T b).1
  · rw [ite_eq_left hb]
    exact taggedMixedChildMeetValue_bound D hρ g _ x _
  · rw [ite_eq_right hb]
    norm_num

theorem singleChildRankPair_integrable {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ}
    (T : MarkedSkeleton v k) (child : Fin (v+1)) (j : Fin k) (g : Couplings 1) (x : Fin 1 → ℝ) :
    Integrable (singleChildRankPair D T child j g x) (addressRankMeasure D T) := by
  let _ := Marked.finite_addressRankMeasure D T
  have hm : Measurable (singleChildRankPair D T child j g x) :=
    (singleChildRankPair_measurable_joint hρ T child j g).comp (measurable_prodMk_left (x := x))
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun b => ?_
  rw [Real.norm_eq_abs]
  exact singleChildRankPair_abs_le_one hρ T child j g x b

end SKUpper.Route
