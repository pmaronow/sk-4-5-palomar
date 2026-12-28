module
public import SKUpper.Route.TaggedSingleChildSame
public import SKUpper.Marked.SubdivisionAncestry
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.MatchedReuseRankSumV6
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativeFollowup
open scoped Classical ENNReal

namespace SKUpper.Route
open private ancestryLevel_le ancestor_eq_of_level_eq from SKUpper.Assemblies.III.TaggedEarlierV3
open private addressRanks_ae from SKUpper.Assemblies.III.MatchedReuseRankSumV6
open private addressRankMeasure_structural_singleton measurableSet_structural
  from SKUpper.Assemblies.III.RouteTiedTaggedSame
open private tagVertices tagProduct markedAt originalMark tagValue tag_fresh tag_separate
  cutProduct_iff addressSplit terminalAddr through through_split through_child atVertex children
  legal_choice_addr from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

def SingleTaggedCutAddress {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (a : TreeAddress A.val.base.vertices) : Prop :=
  a = (singleTaggedVertex A,p) ∨ ∃ i : Fin 2, a.1 = A.val.base.skeleton.terminal i

private theorem singleTaggedVertices {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    tagVertices A.val.base p = {singleTaggedVertex A} := by
  let H := A.val.base
  let t := singleTaggedVertex A
  have hNames := singleTaggedVertex_originalNames A
  ext q
  simp only [tagVertices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨_,m,hm,hr⟩
    have hv : m.vertex = q := by
      simpa only [decide_eq_true_eq] using List.find?_some hm
    exact hv.symm.trans (hNames.2 m (List.mem_of_find?_eq_some hm) hr)
  · rintro rfl
    exact ⟨singleTaggedVertex_level A,hNames.1⟩

private theorem singleTaggedTerminal_ancestry_iff {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (i : Fin 2) (a : Fin (A.val.base.vertices+1)) :
    onAncestry A.val.base.skeleton (A.val.base.skeleton.terminal i) a ↔ a = A.val.base.skeleton.terminal i := by
  let T := A.val.base.skeleton
  constructor
  · intro h
    have hle := ancestryLevel_le h
    rw [T.ends] at hle
    have heq : T.level a = 1 := le_antisymm (T.level a).property.2 hle
    exact ancestor_eq_of_level_eq (Subdivision.ancestry_refl T a) h (heq.trans (T.ends i).symm)
  · rintro rfl
    exact Subdivision.ancestry_refl T _

private theorem singleTaggedThrough_iff {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (a : TreeAddress A.val.base.vertices) (ha : legalAddress A.val.base.skeleton a) :
    through A.val.base.skeleton (singleTaggedVertex A) a ↔ SingleTaggedCutAddress A a := by
  let T := A.val.base.skeleton
  let t := singleTaggedVertex A
  have ht : T.level t = p := singleTaggedVertex_level A
  have hC : children T t = {T.terminal 0,T.terminal 1} := (singleTaggedVertex_children A hp).2
  have hv : atVertex T t = (t,p) := Prod.ext rfl ht
  constructor
  · intro h
    rcases through_split T ha h with h | ⟨j,hj,hjA⟩
    · exact Or.inl (h.trans hv)
    · rw [hC] at hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inr ⟨0,(singleTaggedTerminal_ancestry_iff A _ _).1 hjA⟩
      · obtain rfl := Finset.mem_singleton.mp hj
        exact Or.inr ⟨1,(singleTaggedTerminal_ancestry_iff A _ _).1 hjA⟩
  · rintro (rfl | ⟨i,hi⟩)
    · rw [← hv]
      exact ⟨Subdivision.ancestry_refl T t,le_rfl⟩
    · have hchild : T.terminal i ∈ children T t := by
        rw [hC]
        fin_cases i <;> simp
      exact (through_child T ha hchild ((singleTaggedTerminal_ancestry_iff A i _).2 hi)).1

private theorem singleTaggedSplit_iff {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (a b : TreeAddress A.val.base.vertices)
    (ha : legalAddress A.val.base.skeleton a) (hb : legalAddress A.val.base.skeleton b) :
    addressSplit A.val.base.skeleton (singleTaggedVertex A) a b ↔
      SingleTaggedCutAddress A a ∧ SingleTaggedCutAddress A b ∧
        ∀ i : Fin 2, ¬(a.1 = A.val.base.skeleton.terminal i ∧ b.1 = A.val.base.skeleton.terminal i) := by
  let T := A.val.base.skeleton
  let t := singleTaggedVertex A
  have hC : children T t = {T.terminal 0,T.terminal 1} := (singleTaggedVertex_children A hp).2
  unfold addressSplit
  rw [singleTaggedThrough_iff A hp a ha,singleTaggedThrough_iff A hp b hb]
  refine and_congr_right' (and_congr_right' ?_)
  constructor
  · intro h i hab
    have hc : T.terminal i ∈ children T t := by
      rw [hC]
      fin_cases i <;> simp
    exact h ⟨T.terminal i,hc,(singleTaggedTerminal_ancestry_iff A _ _).2 hab.1,
      (singleTaggedTerminal_ancestry_iff A _ _).2 hab.2⟩
  · rintro h ⟨j,hj,ha',hb'⟩
    rw [hC] at hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h 0 ⟨(singleTaggedTerminal_ancestry_iff A _ _).1 ha',
        (singleTaggedTerminal_ancestry_iff A _ _).1 hb'⟩
    · obtain rfl := Finset.mem_singleton.mp hj
      exact h 1 ⟨(singleTaggedTerminal_ancestry_iff A _ _).1 ha',
        (singleTaggedTerminal_ancestry_iff A _ _).1 hb'⟩

theorem singleTaggedFirstSeparate_iff {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (b c : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) (hc : legalChoice D A.val.base.skeleton c) :
    let a := choiceAddress D A.val.base.skeleton b
    let d := choiceAddress D A.val.base.skeleton c
    let U := A.val.first.separate b c
    atOriginalTag U.after (U.first,U.second) p ↔
      SingleTaggedCutAddress A a ∧ SingleTaggedCutAddress A d ∧
        ∀ i : Fin 2, ¬(a.1 = A.val.base.skeleton.terminal i ∧ d.1 = A.val.base.skeleton.terminal i) := by
  intro a d U
  have h := tag_separate A.val.firstGeometry hp hb hc
  change tagValue p U = tagProduct A.val.base p a d at h
  rw [tagProduct,singleTaggedVertices A,Finset.sum_singleton,cutProduct_iff _ (legal_choice_addr hb)
    (legal_choice_addr hc)] at h
  unfold tagValue at h
  rw [singleTaggedSplit_iff A hp a d (legal_choice_addr hb) (legal_choice_addr hc)] at h
  by_cases htag : atOriginalTag U.after (U.first,U.second) p <;> simp_all

theorem singleTaggedFirstOldFresh_iff {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (i j : Fin 2) (hij : i ≠ j) (b : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) :
    let U := A.val.first.oldFresh i b
    let a := choiceAddress D A.val.base.skeleton b
    atOriginalTag U.after (U.first,U.second) p ↔
      a = (singleTaggedVertex A,p) ∨ a.1 = A.val.base.skeleton.terminal j := by
  intro U a
  let T := A.val.base.skeleton
  let old := terminalAddr A.val.base i
  have h := tag_fresh A.val.firstGeometry hp i hb
  have hold : legalAddress T old := Or.inl rfl
  have ha := legal_choice_addr hb
  change tagValue p U = tagProduct A.val.base p old a at h
  rw [tagProduct,singleTaggedVertices A,Finset.sum_singleton,cutProduct_iff _ hold ha,
    singleTaggedSplit_iff A hp old a hold ha] at h
  have hOld : SingleTaggedCutAddress A old := Or.inr ⟨i,rfl⟩
  have hTER := (singleTaggedVertex_children A hp).1
  have hinj : Function.Injective T.terminal := by
    intro r s e
    fin_cases r <;> fin_cases s <;> first | rfl | exact (hTER e).elim | exact (hTER e.symm).elim
  have hc : (SingleTaggedCutAddress A old ∧ SingleTaggedCutAddress A a ∧
       ∀ l : Fin 2, ¬(old.1 = T.terminal l ∧ a.1 = T.terminal l)) ↔
       a = (singleTaggedVertex A,p) ∨ a.1 = T.terminal j := by
    constructor
    · rintro ⟨_, (e | ⟨l,hl⟩),hn⟩
      · exact Or.inl e
      · have hi : l ≠ i := fun e => hn i ⟨rfl,e ▸ hl⟩
        have hj : l = j := by
          fin_cases i <;> fin_cases j <;> fin_cases l <;> first | rfl | contradiction
        exact Or.inr (hj ▸ hl)
    · rintro (e | e)
      · refine ⟨hOld,Or.inl e,fun l h => ?_⟩
        have hp1 : p < (1 : Level) := hp.2
        have hv : singleTaggedVertex A = T.terminal l := (congrArg Prod.fst e).symm.trans h.2
        exact hp1.ne ((singleTaggedVertex_level A).symm.trans ((congrArg T.level hv).trans (T.ends l)))
      · refine ⟨hOld,Or.inr ⟨j,e⟩,fun l ⟨hi,hl⟩ => ?_⟩
        exact hij ((hinj hi).trans (hinj (e.symm.trans hl)).symm)
  rw [hc] at h
  unfold tagValue at h
  change atOriginalTag U.after (U.first,U.second) p ↔ a = (singleTaggedVertex A,p) ∨ a.1 = T.terminal j
  by_cases htag : atOriginalTag U.after (U.first,U.second) p <;>
    by_cases haddr : a = (singleTaggedVertex A,p) ∨ a.1 = T.terminal j <;> simp [htag,haddr] at h ⊢

theorem singleTaggedCut_rankIntegral {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p)
    (F : AddressChoice A.val.base.vertices → ℝ) :
    (∫ b, if choiceAddress D A.val.base.skeleton b = (singleTaggedVertex A,p) then F b else 0
      ∂addressRankMeasure D A.val.base.skeleton) = cdf D p * F (.inl (singleTaggedVertex A)) := by
  let T := A.val.base.skeleton
  let t := singleTaggedVertex A
  let S : Set (AddressChoice A.val.base.vertices) := {Sum.inl t}
  have hS : MeasurableSet S := measurableSet_structural t
  have hq : MeasurableSet {w : ℝ | freeQuantile D w ≠ p} :=
    (parisiFreeQuantile_measurable D.profile.val D.s) (measurableSet_singleton p).compl
  have hAddr := addressRanks_ae T hq hatom
  have he : (fun b => if choiceAddress D T b = (t,p) then F b else 0) =ᵐ[addressRankMeasure D T] S.indicator F := by
    filter_upwards [hAddr] with b hGood
    cases b with
    | inl i =>
      by_cases hi : i = t
      · subst i
        have h : choiceAddress D T (.inl t) = (t,p) := Prod.ext rfl (singleTaggedVertex_level A)
        simp [S,h]
      · have h : choiceAddress D T (.inl i) ≠ (t,p) := fun eq => hi (congrArg Prod.fst eq)
        simp [S,hi,h]
    | inr iw =>
      have h : choiceAddress D T (.inr iw) ≠ (t,p) := by
        intro e
        exact hGood iw.2 (by simp [choiceRanks]) (congrArg Prod.snd e)
      simp [S,h]
  rw [integral_congr_ae he,integral_indicator hS,
    setIntegral_congr_fun hS (g := fun _ => F (.inl t)) (by
      intro b hb
      have e : b = Sum.inl t := hb
      rw [e]),setIntegral_const,smul_eq_mul]
  rw [addressRankMeasure_structural_singleton T t,singleTaggedVertex_degree A hp,singleTaggedVertex_level A]
  norm_num
  exact Or.inl rfl

end SKUpper.Route
