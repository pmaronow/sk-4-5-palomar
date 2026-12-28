module
public import SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.RouteSingleForkSameArmPhysical
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace SKUpper.Route
open TaggedEarlierV3 Marked
open private oldFresh_meet keep_terminal_point source_terminal_legal
  from SKUpper.Assemblies.III.RouteSingleForkSameArmPhysical

private theorem oldFresh_pairMeet {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (hg : CanonicalAppendGeometry S)
    (l : Fin k) (a : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a) :
    let B := S.oldFresh l a
    pairMeet B.after.original (B.first,B.second) =
      addressMeet H.skeleton (H.skeleton.terminal l,1) (choiceAddress D H.skeleton a) := by
  intro B
  obtain ⟨j,loc,hfirst,hfresh,_,_⟩ := hg.2.1 l a ha
  change B.first = B.keep.spin l at hfirst
  change FreshExit B j B.second at hfresh
  have hlegal : legalAddress H.skeleton (choiceAddress D H.skeleton a) := by
    cases a with
    | inl i => exact Or.inl rfl
    | inr ia => exact ha.2
  rw [hfirst]
  by_cases top : (choiceAddress D H.skeleton a).2 = 1
  · have htop : B.after.skeleton.level j = 1 :=
      (congrArg Prod.snd loc).symm.trans ((B.keep.same_time _ hlegal).trans top)
    have ht : B.after.skeleton.terminal B.second = j := by
      simpa only [FreshExit,htop,ite_true] using hfresh.2
    have hpoint : B.keep.point (choiceAddress D H.skeleton a) =
        (B.after.skeleton.terminal B.second,1) := by
      change B.keep.point (choiceAddress D H.skeleton a) = (j,B.after.skeleton.level j) at loc
      rw [ht]
      exact loc.trans (Prod.ext rfl htop)
    rw [pairMeet, terminalMeets_of_contraction _ _ _ _ ⟨B.after.contraction⟩,
      ← keep_terminal_point B l, ← hpoint]
    exact B.keep.ancestry _ _ (source_terminal_legal _ _) hlegal
  · exact oldFresh_meet B hlegal loc hfresh (lt_of_le_of_ne (choiceAddress D H.skeleton a).2.property.2 top) l

theorem oldFresh_atOriginalTag_iff {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (hg : CanonicalAppendGeometry S) {i : Fin (H.vertices+1)}
    (named : OriginalNamesAt H i) {p : Level} (hi : H.skeleton.level i = p)
    (l : Fin k) (a : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a) :
    let B := S.oldFresh l a
    atOriginalTag B.after (B.first,B.second) p ↔
      addressMeet H.skeleton (H.skeleton.terminal l,1) (choiceAddress D H.skeleton a) = p ∧
        onAncestry H.skeleton i (H.skeleton.terminal l) := by
  intro B
  obtain ⟨j,_,hfirst,_,_,marks⟩ := hg.2.1 l a ha
  change B.first = B.keep.spin l at hfirst
  have named' := named.keep B marks (newMarks_haveRanks H.nextMark j a)
  have meet := oldFresh_pairMeet hg l a ha
  have level : B.after.skeleton.level (B.keep.vertex i) = H.skeleton.level i := by
    have h := B.keep.same_time (i,H.skeleton.level i) (Or.inl rfl)
    rwa [B.keep.keep_vertex] at h
  have anc : onAncestry B.after.skeleton (B.keep.vertex i) (B.after.skeleton.terminal B.first) ↔
      onAncestry H.skeleton i (H.skeleton.terminal l) := by
    rw [hfirst, ← vertexMeet_iff, ← vertexMeet_iff, ← B.keep.keep_vertex i,
      ← keep_terminal_point B l, B.keep.ancestry _ _ (Or.inl rfl) (source_terminal_legal _ _),level]
  rw [named'.tag_iff]
  change (_ = p ∧ B.after.testedVertex (B.first,B.second) = B.keep.vertex i) ↔ _
  rw [show pairMeet B.after.original (B.first,B.second) = _ from meet]
  obtain ⟨testedLevel,testedAnc,_,_⟩ := commonPointGeometry B.after.contraction B.first B.second
  change B.after.skeleton.level (B.after.testedVertex (B.first,B.second)) = _ at testedLevel
  change onAncestry B.after.skeleton (B.after.testedVertex (B.first,B.second))
    (B.after.skeleton.terminal B.first) at testedAnc
  constructor
  · rintro ⟨h,hv⟩
    exact ⟨h,anc.mp (hv ▸ testedAnc)⟩
  · rintro ⟨h,hl⟩
    exact ⟨h,ancestor_eq_of_level_eq testedAnc (anc.mpr hl)
      (testedLevel.trans ((meet.trans h).trans (level.trans hi).symm))⟩

theorem taggedOldFreshIntegral_eq_addressGate {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hk : 0 < k) {S : AddressedSource D H} (hg : CanonicalAppendGeometry S)
    {i : Fin (H.vertices+1)} (named : OriginalNamesAt H i) {p : Level}
    (hi : H.skeleton.level i = p) (l : Fin k) (F : AddressChoice H.vertices → ℝ) :
    (∫ a, (let B := S.oldFresh l a
      if atOriginalTag B.after (B.first,B.second) p then F a else 0)
      ∂addressRankMeasure D H.skeleton) =
      ∫ a, if addressMeet H.skeleton (H.skeleton.terminal l,1)
          (choiceAddress D H.skeleton a) = p ∧ onAncestry H.skeleton i (H.skeleton.terminal l)
        then F a else 0 ∂addressRankMeasure D H.skeleton := by
  apply integral_congr_ae
  filter_upwards [(addressRankMeasureLaw D H.vertices k H.skeleton hk).2.1] with a ha
  exact if_congr (oldFresh_atOriginalTag_iff hg named hi l a ha) rfl rfl

def restrictedTiedSecondMomentOnAddresses {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4) (u : A.val.FirstChoice) : ℝ :=
  let U := u.apply A.val.first
  let T := U.after.skeleton
  let i := U.keep.vertex (A.val.base.contraction.point [.advance]).1
  oldAndCurrentIntegral (D := D) U.after (fun v =>
    let X := A.val.summand u v
    let pay := scalarPairMoment D X a b {0,1,2}
    match v with
    | .oldFresh l c =>
        if addressMeet T (T.terminal l,1) (choiceAddress D T c) = p ∧ onAncestry T i (T.terminal l)
        then pay else 0
    | _ => if atOriginalTag X.history X.second p then pay else 0)

theorem restrictedTiedSecondMoment_eq_onAddresses {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4) (u : A.val.FirstChoice)
    (hu : currentMoveLegal (D := D) A.val.base u) :
    restrictedSecondMoment A.val a b p u = restrictedTiedSecondMomentOnAddresses A a b u := by
  let U := u.apply A.val.first
  let i := U.keep.vertex (A.val.base.contraction.point [.advance]).1
  obtain ⟨j,hj,hlevel,named⟩ := tiedOriginalNamesAt A
  have e : (A.val.base.contraction.point [.advance]).1 = j := congrArg Prod.fst hj
  obtain ⟨_, hm, hdrawn⟩ := legalMoveAppendMarks A.val.firstGeometry u hu
  have named' : OriginalNamesAt U.after i :=
    (show i = U.keep.vertex j from congrArg U.keep.vertex e).symm ▸ named.keep U hm hdrawn
  have hi : U.after.skeleton.level i = p := by
    have h := U.keep.same_time (j,A.val.base.skeleton.level j) (Or.inl rfl)
    rw [U.keep.keep_vertex, hlevel] at h
    exact (congrArg (fun k => U.after.skeleton.level (U.keep.vertex k)) e).trans h
  unfold restrictedSecondMoment restrictedTiedSecondMomentOnAddresses
  dsimp only
  apply oldAndCurrentIntegral_congr _ (Nat.zero_lt_of_lt U.first.isLt)
  intro v hv
  cases v with
  | oldFresh l c =>
    exact if_congr (oldFresh_atOriginalTag_iff (A.val.secondGeometry u) named' hi l c hv) rfl rfl
  | oldPair => rfl
  | separate => rfl
  | same => rfl
  | branch => rfl

theorem restrictedTiedMoment_eq_onAddresses {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (a b : Fin 4)
    (hatom : ∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z) :
    restrictedScalarJointMoment D A.val a b p p =
      oldAndCurrentIntegral (D := D) A.val.base (fun u =>
        let U := u.apply A.val.first
        if atOriginalTag U.after (U.first,U.second) p then
          restrictedTiedSecondMomentOnAddresses A a b u
        else 0) := by
  rw [restrictedMoment_firstTag A.val a b p p hatom]
  apply oldAndCurrentIntegral_congr _ (by decide)
  intro u hu
  dsimp only
  rw [restrictedTiedSecondMoment_eq_onAddresses A a b u hu]

end SKUpper.Route
