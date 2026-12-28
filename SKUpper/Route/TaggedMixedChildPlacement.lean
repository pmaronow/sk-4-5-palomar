module
public import SKUpper.Route.TaggedMixedChildCuts
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SKUpper.Route

open private children child_unique child_lt anc_levels from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

def taggedCutPartSet {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1)) :
    Finset (Option (Fin (v+1))) :=
  insert none ((taggedVertexChildren T q).map ⟨some,fun _ _ h => Option.some.inj h⟩)

def taggedCutPairs {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1)) :
    Finset (Option (Fin (v+1)) × Option (Fin (v+1))) :=
  ((taggedCutPartSet T q).product (taggedCutPartSet T q)).filter (fun p => p.1 = none ∨ p.1 ≠ p.2)

def taggedInCutPart {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (p : Option (Fin (v+1))) (a : TreeAddress v) : Prop :=
  match p with
  | none => a = (q,T.level q)
  | some i => onAncestry T i a.1

private theorem taggedCutPartSet_some {v k : ℕ} (T : MarkedSkeleton v k) (q i : Fin (v+1)) :
    some i ∈ taggedCutPartSet T q ↔ i ∈ taggedVertexChildren T q := by
  simp [taggedCutPartSet]

private theorem taggedCutPartSet_none {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1)) :
    none ∈ taggedCutPartSet T q := Finset.mem_insert_self _ _

private theorem taggedCutPairs_mem {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (p : Option (Fin (v+1)) × Option (Fin (v+1))) :
    p ∈ taggedCutPairs T q ↔
      p.1 ∈ taggedCutPartSet T q ∧ p.2 ∈ taggedCutPartSet T q ∧
        (p.1 = none ∨ p.1 ≠ p.2) := by
  simp [taggedCutPairs,and_assoc]

private theorem taggedInCutPart_unique {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    {p r : Option (Fin (v+1))} (hp : p ∈ taggedCutPartSet T q) (hr : r ∈ taggedCutPartSet T q)
    {a : TreeAddress v} (hpa : taggedInCutPart T q p a) (hra : taggedInCutPart T q r a) :
    p = r := by
  cases p with
  | none =>
    cases r with
    | none => rfl
    | some j =>
      have he : a = (q,T.level q) := hpa
      have h : onAncestry T j q := by
        change onAncestry T j a.1 at hra
        rw [he] at hra
        exact hra
      have hj : j ∈ children T q := (taggedCutPartSet_some T q j).mp hr
      exact ((child_lt T hj).not_ge (anc_levels T h)).elim
  | some i =>
    cases r with
    | none =>
      have he : a = (q,T.level q) := hra
      have h : onAncestry T i q := by
        change onAncestry T i a.1 at hpa
        rw [he] at hpa
        exact hpa
      have hi : i ∈ children T q := (taggedCutPartSet_some T q i).mp hp
      exact ((child_lt T hi).not_ge (anc_levels T h)).elim
    | some j =>
      have hi : i ∈ children T q := (taggedCutPartSet_some T q i).mp hp
      have hj : j ∈ children T q := (taggedCutPartSet_some T q j).mp hr
      exact congrArg some (child_unique T hi hj hpa hra)

theorem taggedAddressCut_iff_cutPair {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (a b : TreeAddress v) (ha : legalAddress T a) (hb : legalAddress T b) :
    taggedAddressCut T q a b ↔ ∃ p ∈ taggedCutPairs T q,
      taggedInCutPart T q p.1 a ∧ taggedInCutPart T q p.2 b := by
  rw [taggedAddressCut_iff_child_placements T q a b ha hb]
  constructor
  · rintro (⟨eA,eB⟩ | ⟨eA,j,hj,hJ⟩ | ⟨eB,i,hi,hI⟩ | ⟨i,hi,j,hj,ne,hI,hJ⟩)
    · exact ⟨(none,none),(taggedCutPairs_mem T q _).2
        ⟨taggedCutPartSet_none T q,taggedCutPartSet_none T q,Or.inl rfl⟩,eA,eB⟩
    · exact ⟨(none,some j),(taggedCutPairs_mem T q _).2
        ⟨taggedCutPartSet_none T q,(taggedCutPartSet_some T q j).2 hj,Or.inl rfl⟩,eA,hJ⟩
    · exact ⟨(some i,none),(taggedCutPairs_mem T q _).2
        ⟨(taggedCutPartSet_some T q i).2 hi,taggedCutPartSet_none T q,Or.inr (by simp)⟩,hI,eB⟩
    · exact ⟨(some i,some j),(taggedCutPairs_mem T q _).2
        ⟨(taggedCutPartSet_some T q i).2 hi,(taggedCutPartSet_some T q j).2 hj,
          Or.inr (fun e => ne (Option.some.inj e))⟩,hI,hJ⟩
  · intro ex
    obtain ⟨⟨p,r⟩,hp,hA,hB⟩ := ex
    obtain ⟨hP,hR,hOrder⟩ := (taggedCutPairs_mem T q (p,r)).1 hp
    cases p <;> cases r
    · exact Or.inl ⟨hA,hB⟩
    · next j =>
      exact Or.inr (Or.inl ⟨hA,j,(taggedCutPartSet_some T q j).1 hR,hB⟩)
    · next i =>
      exact Or.inr (Or.inr (Or.inl ⟨hB,i,(taggedCutPartSet_some T q i).1 hP,hA⟩))
    · next i j =>
      refine Or.inr (Or.inr (Or.inr ⟨i,(taggedCutPartSet_some T q i).1 hP,
        j,(taggedCutPartSet_some T q j).1 hR,?_,hA,hB⟩))
      intro h
      subst j
      exact (hOrder.resolve_left (by simp)) rfl

theorem taggedAddressCut_eq_cutPairSum {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (a b : TreeAddress v) (ha : legalAddress T a) (hb : legalAddress T b) (x : ℝ) :
    (if taggedAddressCut T q a b then x else 0) =
      ∑ p ∈ taggedCutPairs T q, if taggedInCutPart T q p.1 a ∧ taggedInCutPart T q p.2 b then x else 0 := by
  by_cases h : taggedAddressCut T q a b
  · obtain ⟨p,hp,hp₁,hp₂⟩ := (taggedAddressCut_iff_cutPair T q a b ha hb).1 h
    rw [ite_eq_left h, Finset.sum_eq_single_of_mem p hp, ite_eq_left ⟨hp₁,hp₂⟩]
    intro r hr hn
    apply ite_eq_right
    rintro ⟨hr₁,hr₂⟩
    have h₁ := (taggedCutPairs_mem T q p).1 hp
    have h₂ := (taggedCutPairs_mem T q r).1 hr
    exact hn (Prod.ext
      (taggedInCutPart_unique T q h₂.1 h₁.1 hr₁ hp₁)
      (taggedInCutPart_unique T q h₂.2.1 h₁.2.1 hr₂ hp₂))
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    exact ite_eq_right fun he =>
      h ((taggedAddressCut_iff_cutPair T q a b ha hb).2 ⟨p,hp,he⟩)

theorem measurableSet_taggedRankCutPart {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k)
    (q : Fin (v+1)) (p : Option (Fin (v+1))) :
    MeasurableSet {b : AddressChoice v | taggedInCutPart T q p (choiceAddress D T b)} := by
  cases p with
  | none => exact measurable_choiceAddress D T (measurableSet_singleton _)
  | some c =>
    exact (measurable_choiceAddress D T).fst
      ((Set.to_countable {i : Fin (v+1) | onAncestry T c i}).measurableSet)

end SKUpper.Route
