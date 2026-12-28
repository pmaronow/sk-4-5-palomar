module
public import SKUpper.Route.TaggedSingleChildPlacement
public import SKUpper.Route.TaggedMixedChildPayoff
import all SKUpper.Route.TaggedSingleChildPlacement
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Route.TaggedMixedChildSeparate
import SKUpper.Marked.SubdivisionAncestry
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route
open private keptPairMeet from SKUpper.Assemblies.III.TaggedEarlierV3
open private legal_choice_addr meet_vertex children atVertex from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private freshExit_old_pairMeet nativeMeet_comm addressMeet_comm
  from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem singleFirstSeparate_trueContacts {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior)
    (i j : Fin 2) (hne : i ≠ j) (b c : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) (hc : legalChoice D A.val.base.skeleton c) :
    let T := A.val.base.skeleton
    let t := singleTaggedVertex A
    let α := choiceAddress D T b
    let γ := choiceAddress D T c
    (α = (t,p) ∨ α.1 = T.terminal i) → (γ = (t,p) ∨ γ.1 = T.terminal j) →
    let U := A.val.first.separate b c
    let G := U.after.original
    atOriginalTag U.after (U.first,U.second) p ∧
      pairMeet G (U.keep.spin i,U.first) = α.2 ∧
      pairMeet G (U.keep.spin j,U.second) = γ.2 ∧
      pairMeet G (U.keep.spin i,U.keep.spin j) = p ∧
      pairMeet G (U.keep.spin i,U.second) = p ∧
      pairMeet G (U.first,U.keep.spin j) = p := by
  intro T t α γ hA hC U G
  have ht : T.level t = p := singleTaggedVertex_level A
  have hp1 : p < (1 : Level) := hp.2
  have hTermInj : Function.Injective T.terminal := by
    have h := (singleTaggedVertex_children A hp).1
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h e).elim | exact (h e.symm).elim
  have no (l : Fin 2) : t ≠ T.terminal l :=
    fun e => hp1.ne (ht.symm.trans ((congrArg T.level e).trans (T.ends l)))
  have hChild (l : Fin 2) : T.terminal l ∈ children T t := by
    change T.terminal l ∈ taggedVertexChildren T t
    rw [(singleTaggedVertex_children A hp).2]
    have choices : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases choices l with he | he
    · exact Finset.mem_insert.mpr (Or.inl (congrArg T.terminal he))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg T.terminal he)))
  have hAlegal : legalAddress T α := legal_choice_addr hb
  have hClegal : legalAddress T γ := legal_choice_addr hc
  have hO (l : Fin 2) : legalAddress T (T.terminal l,1) := Or.inl (T.ends l).symm
  have hT : (t,p) = atVertex T t := Prod.ext rfl ht.symm
  have hCutMeet (l : Fin 2) : addressMeet T (T.terminal l,1) (t,p) = p := by
    have hTh := (singleTaggedThrough_iff A hp (T.terminal l,1) (hO l)).2 (Or.inr ⟨l,rfl⟩)
    exact (addressMeet_comm T _ _).trans ((congrArg (fun e => addressMeet T e (T.terminal l,1)) hT).trans
      (((meet_vertex T t (hO l)).2 hTh).trans ht))
  have localMeet (l : Fin 2) (a : TreeAddress A.val.base.vertices)
      (h : a = (t,p) ∨ a.1 = T.terminal l) : addressMeet T (T.terminal l,1) a = a.2 := by
    rcases h with eq | e
    · rw [eq]
      exact hCutMeet l
    · change (if T.terminal l = a.1 then min 1 a.2 else _) = a.2
      rw [ite_eq_left e.symm]
      exact min_eq_right (show a.2 ≤ (1 : Level) from a.2.property.2)
  have crossMeet (l m : Fin 2) (hlm : l ≠ m)
      (a : TreeAddress A.val.base.vertices) (ha : legalAddress T a)
      (h : a = (t,p) ∨ a.1 = T.terminal m) : addressMeet T (T.terminal l,1) a = p := by
    rcases h with eq | e
    · rw [eq]
      exact hCutMeet l
    · have h1 : onAncestry T (T.terminal l) (T.terminal l) := Subdivision.ancestry_refl T _
      have h2 := (singleTaggedTerminal_ancestry_iff A m a.1).2 e
      exact (crossChildMeet T t _ _ (hChild l) (hChild m) (fun h => hlm (hTermInj h))
        _ _ (hO l) ha h1 h2).trans ht
  have hTag : atOriginalTag U.after (U.first,U.second) p := by
    apply (singleTaggedFirstSeparate_iff A hp b c hb hc).2
    refine ⟨hA.imp_right (fun h => ⟨i,h⟩),hC.imp_right (fun h => ⟨j,h⟩),?_⟩
    rintro l ⟨ha,hc⟩
    rcases hA with ha' | hi
    · exact no l ((congrArg Prod.fst ha').symm.trans ha)
    · rcases hC with hc' | hj
      · exact no l ((congrArg Prod.fst hc').symm.trans hc)
      · exact hne (hTermInj (hi.symm.trans (ha.trans (hc.symm.trans hj))))
  have hOld : pairMeet A.val.base.original (i,j) = p := by
    rw [A.property.1.2]
    fin_cases i <;> fin_cases j <;> first | contradiction | rfl
  obtain ⟨v,w,hv,hw,hFirst,hSecond,_,_,_⟩ := A.val.firstGeometry.2.2.1 b c hb hc
  let same := sameOriginalTerminal_of_contraction
  refine ⟨hTag,?_,?_,(keptPairMeet U _ _).trans hOld,?_,?_⟩
  · exact (freshExit_old_pairMeet same U α hAlegal v hv U.first hFirst i).trans (localMeet i α hA)
  · exact (freshExit_old_pairMeet same U γ hClegal w hw U.second hSecond j).trans (localMeet j γ hC)
  · exact (freshExit_old_pairMeet same U γ hClegal w hw U.second hSecond i).trans (crossMeet i j hne γ hClegal hC)
  · exact (nativeMeet_comm same U.after _ _).trans ((freshExit_old_pairMeet same U α hAlegal v hv
      U.first hFirst j).trans (crossMeet j i hne.symm α hAlegal hA))

end SKUpper.Route
