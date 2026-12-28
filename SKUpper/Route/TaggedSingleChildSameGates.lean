module
public import SKUpper.Route.TaggedSingleChildSameRoster
import all SKUpper.Route.TaggedSingleChildSameOld
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route
open private CommonTaggedFork from SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
open private OriginalNamesAt.keep from SKUpper.Assemblies.III.RouteTiedTaggedSame
open private tag_separate tag_fresh tagValue tagProduct tagVertices markedAt originalMark cutProduct_iff
  addressSplit legal_choice_addr atVertex through through_split through_child terminalAddr child_unique children
  from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private theorem sameFirstNames {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p < 1) :
    let U := A.val.first.same (.inl (singleTaggedVertex A))
    let q := U.keep.vertex (singleTaggedVertex A)
    tagVertices U.after p = {q} := by
  intro U q
  obtain ⟨i,_,_,_,_,_,marks⟩ := A.val.firstGeometry.2.2.2.1 (.inl (singleTaggedVertex A)) trivial
  have named := (singleTaggedVertex_originalNames A).keep U marks (by simp [newChoiceMark])
  have lev : U.after.skeleton.level q = p := (singleSameFirst_contact A hp).level
  ext c
  simp only [tagVertices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨_,m,hm,mr⟩
    have h : m.vertex = c := by simpa only [decide_eq_true_eq] using List.find?_some hm
    exact h.symm.trans (named.2 m (List.mem_of_find?_eq_some hm) mr)
  · rintro rfl
    exact ⟨lev,named.1⟩

private theorem through_iff_owner {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (own : Fin k ≃ {c : Fin (v+1) // c ∈ taggedVertexChildren T q})
    (a : TreeAddress v) (ha : legalAddress T a) :
    through T q a ↔ a = (q,T.level q) ∨ ∃ i : Fin k, onAncestry T (own i).1 a.1 := by
  constructor
  · intro h
    rcases through_split T ha h with e | ⟨c,hc,h⟩
    · exact Or.inl e
    · obtain ⟨i,hi⟩ := own.surjective ⟨c,hc⟩
      exact Or.inr ⟨i,(congrArg Subtype.val hi).symm ▸ h⟩
  · rintro (rfl | ⟨i,hi⟩)
    · exact ⟨⟨0,Nat.zero_le _,rfl⟩,le_rfl⟩
    · exact (through_child T ha (own i).2 hi).1

private theorem shared_iff_owner {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (own : Fin k ≃ {c : Fin (v+1) // c ∈ taggedVertexChildren T q}) (a b : TreeAddress v) :
    (∃ c ∈ children T q, onAncestry T c a.1 ∧ onAncestry T c b.1) ↔
      ∃ i : Fin k, onAncestry T (own i).1 a.1 ∧ onAncestry T (own i).1 b.1 := by
  constructor
  · rintro ⟨c,hc,ha,hb⟩
    obtain ⟨i,hi⟩ := own.surjective ⟨c,hc⟩
    have h := congrArg Subtype.val hi
    exact ⟨i,h.symm ▸ ha,h.symm ▸ hb⟩
  · rintro ⟨i,ha,hb⟩
    exact ⟨(own i).1,(own i).2,ha,hb⟩

private theorem iff_of_tagIndicator_eq {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then (1 : ℝ) else 0) = (if Q then 1 else 0)) : P ↔ Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

theorem singleSameSecondSeparate_tag_iff {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let q := U.keep.vertex (singleTaggedVertex A)
    ∀ (own : Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T q})
      (a b : AddressChoice U.after.vertices), legalChoice D T a → legalChoice D T b →
      let α := choiceAddress D T a
      let γ := choiceAddress D T b
      let V := (A.val.second u).separate a b
      atOriginalTag V.after (V.first,V.second) p ↔
        (α = (q,p) ∨ ∃ i, onAncestry T (own i).1 α.1) ∧
        (γ = (q,p) ∨ ∃ i, onAncestry T (own i).1 γ.1) ∧
        ¬∃ i, onAncestry T (own i).1 α.1 ∧ onAncestry T (own i).1 γ.1 := by
  intro u U T q own a b ha hb α γ V
  have lev : T.level q = p := (singleSameFirst_contact A (show p < (1 : Level) from hp.2)).level
  have hα : legalAddress T α := legal_choice_addr ha
  have hγ : legalAddress T γ := legal_choice_addr hb
  have h := tag_separate (A.val.secondGeometry u) hp ha hb
  change tagValue p V = tagProduct U.after p α γ at h
  rw [tagProduct,(show tagVertices U.after p = {q} from sameFirstNames A hp.2),
    Finset.sum_singleton,cutProduct_iff T hα hγ] at h
  have hs : addressSplit T q α γ ↔
        (α = (q,p) ∨ ∃ i, onAncestry T (own i).1 α.1) ∧
        (γ = (q,p) ∨ ∃ i, onAncestry T (own i).1 γ.1) ∧
        ¬∃ i, onAncestry T (own i).1 α.1 ∧ onAncestry T (own i).1 γ.1 := by
    unfold addressSplit
    rw [through_iff_owner T q own α hα,through_iff_owner T q own γ hγ,shared_iff_owner T q own α γ,lev]
  exact (iff_of_tagIndicator_eq h).trans hs

theorem singleSameSecondOldFresh_tag_iff {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let q := U.keep.vertex (singleTaggedVertex A)
    ∀ (own : Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T q}),
      (∀ i, onAncestry T (own i).1 (T.terminal i)) →
      ∀ (i : Fin U.arity) (a : AddressChoice U.after.vertices), legalChoice D T a →
      let α := choiceAddress D T a
      let V := (A.val.second u).oldFresh i a
      atOriginalTag V.after (V.first,V.second) p ↔
        α = (q,p) ∨ ∃ j, j ≠ i ∧ onAncestry T (own j).1 α.1 := by
  intro u U T q own hAnc i a ha α V
  have lev : T.level q = p := (singleSameFirst_contact A (show p < (1 : Level) from hp.2)).level
  let β := terminalAddr U.after i
  have hα : legalAddress T α := legal_choice_addr ha
  have hβ : legalAddress T β := Or.inl rfl
  have h := tag_fresh (A.val.secondGeometry u) hp i ha
  change tagValue p V = tagProduct U.after p β α at h
  rw [tagProduct,(show tagVertices U.after p = {q} from sameFirstNames A hp.2),
    Finset.sum_singleton,cutProduct_iff T hβ hα] at h
  refine (iff_of_tagIndicator_eq h).trans ?_
  have hold : through T q β := (through_child T hβ (own i).2 (hAnc i)).1
  unfold addressSplit
  rw [through_iff_owner T q own α hα,shared_iff_owner T q own β α,lev]
  constructor
  · rintro ⟨_, (e | ⟨j,haj⟩),hn⟩
    · exact Or.inl e
    · refine Or.inr ⟨j,?_,haj⟩
      rintro rfl
      exact hn ⟨j,hAnc j,haj⟩
  · rintro (e | ⟨j,hji,haj⟩)
    · refine ⟨hold,Or.inl e,?_⟩
      rintro ⟨l,_,hl⟩
      have hlt := (through_child T hα (own l).2 hl).2
      exact (lt_irrefl p) (by simpa only [lev,show α.2 = p from congrArg Prod.snd e] using hlt)
    · refine ⟨hold,Or.inr ⟨j,haj⟩,?_⟩
      rintro ⟨l,hl₁,hl₂⟩
      have hi : l = i := own.injective (Subtype.ext (child_unique T (own l).2 (own i).2 hl₁ (hAnc i)))
      have hj : l = j := own.injective (Subtype.ext (child_unique T (own l).2 (own j).2 hl₂ haj))
      exact hji (hj.symm.trans hi)

theorem taggedFourLabels_at_firstTwo {k : ℕ} (e₀ : Fin 4 ≃ Fin k) (i j : Fin k) (hne : i ≠ j) :
    ∃ e : Fin 4 ≃ Fin k, e 0 = i ∧ e 1 = j := by
  let f := e₀.trans (Equiv.swap (e₀ 0) i)
  have h₀ : f 0 = i := Equiv.swap_apply_left _ _
  let e := f.trans (Equiv.swap (f 1) j)
  have hne₁ : i ≠ f 1 := fun h => Fin.zero_ne_one (f.injective (h₀.trans h))
  refine ⟨e,?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (f 1) j (f 0) = i
  rw [h₀,Equiv.swap_apply_def]
  simp [hne₁,hne]

end SKUpper.Route
