module
public import SKUpper.Route.TaggedTiedFourRankRoster
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators ENNReal

namespace SKUpper.Route

open private restrict_finset_sum from SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

def tiedFourChildRankCone {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (j : Fin (v+1)) : Set (AddressChoice v) :=
  {a | onAncestry T j (choiceAddress D T a).1}

private def tiedFourChildRankContribution {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (j : Fin (v+1)) : Measure (AddressChoice v) :=
  ENNReal.ofReal (((outgoingCount T j : ℝ)-1) * cdf D (T.level j)) • Measure.dirac (.inl j) +
    ((freeRanks D.s).restrict {w | legalAddress T (j,freeQuantile D w)}).map (fun w => .inr (j,w))

private theorem tiedFour_childRankCone_eq_sum {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (j : Fin (v+1)) :
    (addressRankMeasure D T).restrict (tiedFourChildRankCone D T j) =
      ∑ i ∈ Finset.univ.filter (onAncestry T j), tiedFourChildRankContribution D T i := by
  let S := tiedFourChildRankCone D T j
  have hS : MeasurableSet S := ((measurable_choiceAddress D T).fst)
    ((Set.to_countable {i | onAncestry T j i}).measurableSet)
  unfold addressRankMeasure
  rw [restrict_finset_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  let f (w : ℝ) : AddressChoice v := .inr (i,w)
  have hf : Measurable f := measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hPre : f ⁻¹' S = if onAncestry T j i then univ else ∅ := by
    ext w
    by_cases h : onAncestry T j i <;> simp [S,f,tiedFourChildRankCone,choiceAddress,h]
  change (tiedFourChildRankContribution D T i).restrict S = _
  conv_lhs => unfold tiedFourChildRankContribution
  rw [Measure.restrict_add,Measure.restrict_smul,restrict_dirac' hS,
    Measure.restrict_map hf hS,hPre]
  by_cases h : onAncestry T j i
  · have hi : (.inl i : AddressChoice v) ∈ S := h
    simp only [ite_eq_left h,ite_eq_left hi, Measure.restrict_univ,tiedFourChildRankContribution]
    rfl
  · have hi : (.inl i : AddressChoice v) ∉ S := h
    simp only [ite_eq_right h,ite_eq_right hi,smul_zero,Measure.restrict_empty,Measure.map_zero,add_zero]

structure TiedFourTwoLeafChild {v k : ℕ} (T : MarkedSkeleton v k)
    (root split : Fin (v+1)) (left right : Fin k) : Prop where
  split_nonroot : split ≠ 0
  split_parent : T.parent split = root
  split_below_terminal : T.level split < 1
  distinct : T.terminal left ≠ T.terminal right
  left_parent : T.parent (T.terminal left) = split
  right_parent : T.parent (T.terminal right) = split
  left_name : ∀ i, T.terminal i = T.terminal left → i = left
  right_name : ∀ i, T.terminal i = T.terminal right → i = right
  exhaustive : ∀ i, onAncestry T split i → i = split ∨ i = T.terminal left ∨ i = T.terminal right

theorem tiedFour_twoLeafChild_rankLaw {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (root split : Fin (v+1)) (left right : Fin k)
    (child : TiedFourTwoLeafChild T root split left right)
    (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ T.level split) :
    let s := T.level root
    let t := T.level split
    let stem := {w | s < freeQuantile D w ∧ freeQuantile D w < t}
    let ends := {w | t < freeQuantile D w}
    (addressRankMeasure D T).restrict (tiedFourChildRankCone D T split) =
      (ENNReal.ofReal (cdf D t) • Measure.dirac (.inl split) +
        ((freeRanks D.s).restrict stem).map (fun w => .inr (split,w))) +
      (((freeRanks D.s).restrict ends).map (fun w => .inr (T.terminal left,w)) +
        ((freeRanks D.s).restrict ends).map (fun w => .inr (T.terminal right,w))) := by
  intro s t stem ends
  let l := T.terminal left
  let r := T.terminal right
  have lParent : T.parent l = split := child.left_parent
  have rParent : T.parent r = split := child.right_parent
  have lEnd : T.level l = 1 := T.ends left
  have rEnd : T.level r = 1 := T.ends right
  have lNe : l ≠ split := fun h => child.split_below_terminal.ne (h ▸ lEnd)
  have rNe : r ≠ split := fun h => child.split_below_terminal.ne (h ▸ rEnd)
  have lNonzero : l ≠ 0 := fun h => by
    rw [h,T.rootLevel] at lEnd
    exact zero_ne_one lEnd
  have rNonzero : r ≠ 0 := fun h => by
    rw [h,T.rootLevel] at rEnd
    exact zero_ne_one rEnd
  have ancL : onAncestry T split l := lParent ▸ Subdivision.ancestry_parent T l
  have ancR : onAncestry T split r := rParent ▸ Subdivision.ancestry_parent T r
  have hroster : Finset.univ.filter (onAncestry T split) = {split,l,r} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · exact child.exhaustive i
    · rintro (rfl|rfl|rfl)
      · exact Subdivision.ancestry_refl _ _
      · exact ancL
      · exact ancR
  have splitChildren : Finset.univ.filter (fun i => i ≠ 0 ∧ T.parent i = split) = {l,r} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h
      have anc : onAncestry T split i := h.2 ▸ Subdivision.ancestry_parent T i
      rcases child.exhaustive i anc with he|he|he
      · subst i
        exact ((T.parentEarlier split h.1).1.ne h.2).elim
      · exact Or.inl he
      · exact Or.inr he
    · rintro (rfl|rfl)
      · exact ⟨lNonzero,lParent⟩
      · exact ⟨rNonzero,rParent⟩
  have splitNotTerminal : Finset.univ.filter (fun i => T.terminal i = split) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact child.split_below_terminal.ne ((Finset.mem_filter.mp hi).2 ▸ T.ends i)
  have splitDegree : outgoingCount T split = 2 := by
    have hn : l ≠ r := child.distinct
    simp [outgoingCount,splitChildren,splitNotTerminal,hn]
  have leafDegree (i : Fin k) (h : ∀ j, T.terminal j = T.terminal i → j = i) :
      outgoingCount T (T.terminal i) = 1 := by
    have hChildren : Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = T.terminal i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hz,hEq⟩ := (Finset.mem_filter.mp hj).2
      have hlt := (T.parentEarlier j hz).2
      rw [hEq,T.ends i] at hlt
      exact hlt.not_ge (T.level j).property.2
    have hNames : Finset.univ.filter (fun j => T.terminal j = T.terminal i) = {i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨h j,fun e => congrArg T.terminal e⟩
    simp [outgoingCount,hChildren,hNames]
  have rankStem :
      (freeRanks D.s).restrict {w | legalAddress T (split,freeQuantile D w)} =
      (freeRanks D.s).restrict stem := by
    apply Measure.restrict_congr_set
    filter_upwards [hatom] with w hw
    apply propext
    change (freeQuantile D w = T.level split ∨
      freeQuantile D w ∈ Ioo (T.level (T.parent split)) (T.level split)) ↔
        s < freeQuantile D w ∧ freeQuantile D w < t
    rw [child.split_parent]
    exact or_iff_right hw
  have rankLeaf (i : Fin k) (h : T.parent (T.terminal i) = split) :
      {w | legalAddress T (T.terminal i,freeQuantile D w)} = ends := by
    ext w
    change (freeQuantile D w = T.level (T.terminal i) ∨
      freeQuantile D w ∈ Ioo (T.level (T.parent (T.terminal i))) (T.level (T.terminal i))) ↔
      T.level split < freeQuantile D w
    rw [h,T.ends i]
    constructor
    · rintro (h|h)
      · rw [h]
        exact child.split_below_terminal
      · exact h.1
    · intro h
      rcases lt_or_eq_of_le (show freeQuantile D w ≤ (1 : Level) from
        (freeQuantile D w).property.2) with h'|h'
      · exact Or.inr ⟨h,h'⟩
      · exact Or.inl h'
  have splitMass : tiedFourChildRankContribution D T split =
      ENNReal.ofReal (cdf D t) • Measure.dirac (.inl split) +
        ((freeRanks D.s).restrict stem).map (fun w => .inr (split,w)) := by
    rw [tiedFourChildRankContribution,splitDegree,rankStem]
    norm_num
    rfl
  have leafMass (i : Fin k) (hp : T.parent (T.terminal i) = split)
      (hn : ∀ j, T.terminal j = T.terminal i → j = i) :
      tiedFourChildRankContribution D T (T.terminal i) =
        ((freeRanks D.s).restrict ends).map (fun w => .inr (T.terminal i,w)) := by
    rw [tiedFourChildRankContribution,leafDegree i hn,rankLeaf i hp]
    norm_num
  have hFresh : split ∉ ({l,r} : Finset (Fin (v+1))) := by
    simp [lNe.symm,rNe.symm]
  rw [tiedFour_childRankCone_eq_sum,hroster,Finset.sum_insert hFresh,Finset.sum_pair child.distinct,
    splitMass,leafMass left lParent child.left_name,leafMass right rParent child.right_name]

end SKUpper.Route
