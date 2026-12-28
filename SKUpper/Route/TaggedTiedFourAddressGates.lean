module
public import SKUpper.Assemblies.III.RouteTiedTaggedFresh
public import SKUpper.Assemblies.III.RouteEarlierFirstLaterTagCrop
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterTagCrop
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy
open scoped Classical BigOperators

namespace SKUpper.Route

open TaggedEarlierV3
open EarlierFirstLaterTagCrop (freshRank_of_ancestry)
open EarlierFirstLaterRankLaw (laterRanks)
open private freshExit_pairMeet located_meet
  from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private theorem taggedTiedFreshExit_in_cone {D : Trial} {k : ℕ} {H : HistoryTree k}
    {U : AddressedAppend H} {t : Fin (H.vertices+1)} {b : AddressChoice H.vertices}
    {z : Fin (U.after.vertices+1)} {j : Fin U.arity}
    (hb : legalChoice D H.skeleton b) (hcone : b ∈ laterRanks D H.skeleton t)
    (hLoc : Located U (choiceAddress D H.skeleton b) z) (hExit : FreshExit U z j) :
    onAncestry U.after.skeleton (U.keep.vertex t) (U.after.skeleton.terminal j) := by
  have legal := reservedLegalChoice_addressV9 D H.skeleton b hb
  have hz : onAncestry U.after.skeleton (U.keep.vertex t) z :=
    (located_ancestry (show legalAddress H.skeleton (t,H.skeleton.level t) from Or.inl rfl)
      legal (U.keep.keep_vertex t) hLoc).2 hcone
  have h := hExit.2
  split at h
  · rw [h]
    exact hz
  · have hstep := Subdivision.ancestry_parent U.after.skeleton (U.after.skeleton.terminal j)
    rw [h.2.1] at hstep
    exact Subdivision.ancestry_trans _ hz hstep

theorem taggedTiedSeparate_atOriginalTag_iff {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (hS : CanonicalAppendGeometry S)
    {t : Fin (H.vertices+1)} {p : Level} (named : OriginalNamesAt H t)
    (lev : H.skeleton.level t = p) (hp : p < 1)
    (a b : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a) (hb : legalChoice D H.skeleton b) :
    let U := S.separate a b
    atOriginalTag U.after (U.first,U.second) p ↔
      addressMeet H.skeleton (choiceAddress D H.skeleton a) (choiceAddress D H.skeleton b) = p ∧
        a ∈ laterRanks D H.skeleton t ∧ b ∈ laterRanks D H.skeleton t := by
  intro U
  obtain ⟨r,s,hr,hs,hf₁,hf₂,hDistinct,_,hMarks⟩ := hS.2.2.1 a b ha hb
  obtain ⟨E,hm,hRank⟩ := legalMoveAppendMarks hS (.separate a b) ⟨ha,hb⟩
  have tag := named.keep U hm hRank
  have hMeet : pairMeet U.after.original (U.first,U.second) =
      addressMeet H.skeleton (choiceAddress D H.skeleton a) (choiceAddress D H.skeleton b) :=
    (freshExit_pairMeet sameOriginalTerminal_of_contraction U r s hf₁ hf₂ hDistinct).trans
      (located_meet U _ _ (reservedLegalChoice_addressV9 D H.skeleton a ha)
        (reservedLegalChoice_addressV9 D H.skeleton b hb) r s hr hs)
  rw [tag.tag_iff U.first U.second p,hMeet]
  have test := commonPointGeometry U.after.contraction U.first U.second
  constructor
  · rintro ⟨hm,ht⟩
    refine ⟨hm,?_,?_⟩
    · apply freshRank_of_ancestry (lev.symm ▸ hp) ha hr hf₁
      rw [← ht]
      exact test.2.1
    · apply freshRank_of_ancestry (lev.symm ▸ hp) hb hs hf₂
      rw [← ht]
      exact test.2.2.1
  · rintro ⟨hm,ha',hb'⟩
    refine ⟨hm,?_⟩
    have anc := taggedTiedFreshExit_in_cone ha ha' hr hf₁
    have lev' : U.after.skeleton.level (U.keep.vertex t) = p := by
      have k := U.keep.same_time (t,H.skeleton.level t) (Or.inl rfl)
      rw [U.keep.keep_vertex] at k
      exact k.trans lev
    exact ancestor_eq_of_level_eq test.2.1 anc (test.1.trans (hMeet.trans (hm.trans lev'.symm)))

def taggedTiedSecondReadOnAddresses {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u) : ℝ :=
  let U := u.apply A.val.first
  let T := U.after.skeleton
  let i := U.keep.vertex (A.val.base.contraction.point [.advance]).1
  let X := A.val.summand u v
  let pay := scalarPairMoment D X a b {0,1,2}
  match v with
  | .oldPair _ _ _ => if atOriginalTag X.history X.second p then pay else 0
  | .oldFresh l c => if addressMeet T (T.terminal l,1) (choiceAddress D T c) = p ∧
      onAncestry T i (T.terminal l) then pay else 0
  | .separate c e => if addressMeet T (choiceAddress D T c) (choiceAddress D T e) = p ∧
      c ∈ laterRanks D T i ∧ e ∈ laterRanks D T i then pay else 0
  | .same c => if choiceAddress D T c = (i,p) then pay else 0
  | .branch _ _ => 0

theorem restrictedTiedSecondMoment_eq_allAddressGates {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4) (u : A.val.FirstChoice)
    (hu : currentMoveLegal (D := D) A.val.base u) (hp : p < 1) :
    let U := u.apply A.val.first
    restrictedSecondMoment A.val a b p u =
      oldAndCurrentIntegral (D := D) U.after (taggedTiedSecondReadOnAddresses A a b u) := by
  intro U
  let i := U.keep.vertex (A.val.base.contraction.point [.advance]).1
  obtain ⟨t,ht,lev,named⟩ := tiedOriginalNamesAt A
  have eq : (A.val.base.contraction.point [.advance]).1 = t := congrArg Prod.fst ht
  obtain ⟨extra,hMarks,hRanked⟩ := legalMoveAppendMarks A.val.firstGeometry u hu
  have m : OriginalNamesAt U.after i := by
    change OriginalNamesAt U.after (U.keep.vertex (A.val.base.contraction.point [.advance]).1)
    rw [eq]
    exact named.keep U hMarks hRanked
  have lev' : U.after.skeleton.level i = p := by
    change U.after.skeleton.level (U.keep.vertex (A.val.base.contraction.point [.advance]).1) = p
    rw [eq]
    have h := U.keep.same_time (t,A.val.base.skeleton.level t) (Or.inl rfl)
    rw [U.keep.keep_vertex,lev] at h
    exact h
  apply oldAndCurrentIntegral_congr U.after (Nat.zero_lt_of_lt U.first.isLt)
  intro v hv
  cases v with
  | oldPair i j h => rfl
  | oldFresh l c =>
    exact if_congr (oldFresh_atOriginalTag_iff (A.val.secondGeometry u) m lev' l c hv) rfl rfl
  | separate c e =>
    exact if_congr (taggedTiedSeparate_atOriginalTag_iff (A.val.secondGeometry u) m lev' hp c e hv.1 hv.2)
      rfl rfl
  | same c =>
    exact if_congr (same_atOriginalTag_iff (A.val.secondGeometry u) m lev' c hv) rfl rfl
  | branch c w => exact (show False from hv).elim

theorem restrictedTiedMoment_eq_allAddressGates {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4) (hp : p < 1)
    (hatom : ∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z) :
    restrictedScalarJointMoment D A.val a b p p =
      oldAndCurrentIntegral (D := D) A.val.base (fun u =>
        let U := u.apply A.val.first
        if atOriginalTag U.after (U.first,U.second) p then
          oldAndCurrentIntegral (D := D) U.after (taggedTiedSecondReadOnAddresses A a b u)
        else 0) := by
  rw [restrictedMoment_firstTag A.val a b p p hatom]
  apply oldAndCurrentIntegral_congr A.val.base (by decide)
  intro u hu
  dsimp only
  rw [restrictedTiedSecondMoment_eq_allAddressGates A a b u hu hp]

end SKUpper.Route
