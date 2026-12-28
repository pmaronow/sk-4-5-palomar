module
public import SKUpper.Route.TaggedMixedChildPayoff
public import SKUpper.Route.TaggedMixedChildRankSections
public import SKUpper.Route.TaggedMixedChildNative
import all SKUpper.Route.TaggedMixedChildRankSections
import all SKUpper.Route.TaggedMixedChildPayoff
import all SKUpper.Route.TaggedMixedChildSeparate
import all SKUpper.Route.TaggedMixedChildCommon
import all SKUpper.Route.TaggedMixedChildEmptyFresh
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace SKUpper.Route

open private pairMeet_swapValue from SKUpper.Route.TaggedMixedChildPayoff
open private crossChildMeet from SKUpper.Route.TaggedMixedChildSeparate
open private addressMeet_comm from SKUpper.Route.TaggedMixedChildCommon
open private rankedAddress_legal from SKUpper.Route.TaggedMixedChildEmptyFresh
open private children atVertex through_child meet_vertex meet_gt from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private freshExit_old_pairMeet freshExit_pairMeet located_meet pairMeet_keep
    from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

def TaggedArmAddress {v k : ℕ} (T : MarkedSkeleton v k) (q c : Fin (v+1))
    (a : TreeAddress v) : Prop :=
  a = (q,T.level q) ∨ onAncestry T c a.1

private theorem taggedArmAddress_cross {v k : ℕ} (T : MarkedSkeleton v k) (q c d : Fin (v+1))
    (hc : c ∈ taggedVertexChildren T q) (hd : d ∈ taggedVertexChildren T q)
    (hne : c ≠ d) (x y : TreeAddress v) (hx : legalAddress T x) (hy : legalAddress T y)
    (hX : TaggedArmAddress T q c x) (hY : TaggedArmAddress T q d y) :
    addressMeet T x y = T.level q := by
  rcases hX with hX | hX <;> rcases hY with hY | hY
  · rw [hX,hY]
    simp [addressMeet]
  · rw [hX]
    exact (meet_vertex T q hy).2 (through_child T hy (show d ∈ children T q from hd) hY).1
  · rw [hY,addressMeet_comm T x]
    exact (meet_vertex T q hx).2 (through_child T hx (show c ∈ children T q from hc) hX).1
  · exact crossChildMeet T q c d hc hd hne x y hx hy hX hY

private theorem taggedArmAddress_old_le {v k : ℕ} (T : MarkedSkeleton v k) (q c : Fin (v+1))
    (hc : c ∈ taggedVertexChildren T q) (i : Fin k) (hI : onAncestry T c (T.terminal i))
    (x : TreeAddress v) (hx : legalAddress T x) (hX : TaggedArmAddress T q c x) :
    T.level q ≤ addressMeet T (T.terminal i,1) x := by
  have hi : legalAddress T (T.terminal i,1) := Or.inl (T.ends i).symm
  have hChild : c ∈ children T q := hc
  rcases hX with he | hX
  · rw [he,addressMeet_comm T (T.terminal i,1)]
    exact ((meet_vertex T q hi).2 (through_child T hi hChild hI).1).ge
  · exact ((meet_gt T q hi hx (through_child T hi hChild hI).1
      (through_child T hx hChild hX).1).2 ⟨c,hChild,hI,hX⟩).le

def taggedArmMomentValue (D : Trial) (s u v : Level) (leftReuse rightReuse : Prop)
    [Decidable leftReuse] [Decidable rightReuse] : ℝ :=
  let R := responseScalarRow D
  ∫ g, ∫ x,
    (if leftReuse then 1 else taggedMixedChildMeetValue D g s x u) *
    (if rightReuse then 1 else taggedMixedChildMeetValue D g s x v)
    ∂edgeEndpoint R g 0 (varianceMap D s) 0 ∂rowRoot R

private theorem taggedArmMomentValue_congr {D : Trial} {s u v : Level}
    {P P' Q Q' : Prop} [Decidable P] [Decidable P'] [Decidable Q] [Decidable Q']
    (hp : P ↔ P') (hq : Q ↔ Q') :
    taggedArmMomentValue D s u v P Q = taggedArmMomentValue D s u v P' Q' := by
  unfold taggedArmMomentValue
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have h (A B : Prop) [Decidable A] [Decidable B] (hi : A ↔ B) (z : ℝ) :
      (if A then 1 else z) = if B then 1 else z := by
    by_cases ha : A
    · rw [ite_eq_left ha,ite_eq_left (hi.mp ha)]
    · rw [ite_eq_right ha,ite_eq_right (fun hb => ha (hi.mpr hb))]
  rw [h P P' hp, h Q Q' hq]

private theorem taggedArmMoment_from_geometry {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (B : AddressedAppend H) (i j : Fin k) (q c d : Fin (H.vertices+1))
    (hs : H.skeleton.level q < 1) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (hd : d ∈ taggedVertexChildren H.skeleton q) (hne : c ≠ d)
    (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j))
    (a b : TreeAddress H.vertices) (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (hA : TaggedArmAddress H.skeleton q c a) (hB : TaggedArmAddress H.skeleton q d b)
    (hFirst : ∀ l, pairMeet B.after.original (B.keep.spin l,B.first) =
      addressMeet H.skeleton (H.skeleton.terminal l,1) a)
    (hSecond : ∀ l, pairMeet B.after.original (B.keep.spin l,B.second) =
      addressMeet H.skeleton (H.skeleton.terminal l,1) b)
    (hNew : pairMeet B.after.original (B.first,B.second) = addressMeet H.skeleton a b) :
    taggedRawFour D B i j =
      taggedArmMomentValue D (H.skeleton.level q)
        (addressMeet H.skeleton (H.skeleton.terminal i,1) a)
        (addressMeet H.skeleton (H.skeleton.terminal j,1) b)
        (B.keep.spin i = B.first) (B.keep.spin j = B.second) := by
  let T := H.skeleton
  let same := sameOriginalTerminal_of_contraction
  have hiL : legalAddress T (T.terminal i,1) := Or.inl (T.ends i).symm
  have hjL : legalAddress T (T.terminal j,1) := Or.inl (T.ends j).symm
  have ho : pairMeet B.after.original (B.keep.spin i,B.keep.spin j) = T.level q :=
    (pairMeet_keep same B i j).trans ((same H.vertices k T H.original ⟨H.contraction⟩ i j).trans
      (taggedArmAddress_cross T q c d hc hd hne _ _ hiL hjL (Or.inr hi) (Or.inr hj)))
  have h₁ : pairMeet B.after.original (B.keep.spin i,B.second) = T.level q :=
    (hSecond i).trans (taggedArmAddress_cross T q c d hc hd hne _ _ hiL hb (Or.inr hi) hB)
  have h₂ : pairMeet B.after.original (B.first,B.keep.spin j) = T.level q :=
    (pairMeet_swapValue B.after.original _ _).trans ((hFirst j).trans
      (taggedArmAddress_cross T q d c hd hc hne.symm _ _ hjL ha (Or.inr hj) hA))
  have h₃ : pairMeet B.after.original (B.first,B.second) = T.level q :=
    hNew.trans (taggedArmAddress_cross T q c d hc hd hne a b ha hb hA hB)
  have hLa := taggedArmAddress_old_le T q c hc i hi a ha hA
  have hLb := taggedArmAddress_old_le T q d hd j hj b hb hB
  have h := taggedFourSpin_twoPairs_at_cut hρ B.after.original (B.keep.spin i)
    (B.keep.spin j) B.first B.second (T.level q) hs ho h₁ h₂ h₃
    ((hFirst i).symm ▸ hLa) ((hSecond j).symm ▸ hLb)
  change taggedRawFour D B i j = _ at h
  rw [hFirst i,hSecond j] at h
  refine h.trans ?_
  unfold taggedArmMomentValue
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  have hLa' : H.skeleton.level q ≤ addressMeet H.skeleton (H.skeleton.terminal i,1) a := hLa
  have hLb' : H.skeleton.level q ≤ addressMeet H.skeleton (H.skeleton.terminal j,1) b := hLb
  rw [taggedMixedChildMeetValue_of_le D hρ g _ _ hLa' x,
    taggedMixedChildMeetValue_of_le D hρ g _ _ hLb' x]

theorem taggedRawFour_separate_oneInEachArm {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q c d : Fin (H.vertices+1))
    (hs : H.skeleton.level q < 1) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (hd : d ∈ taggedVertexChildren H.skeleton q) (hne : c ≠ d)
    (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j))
    (a b : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a) (hb : legalChoice D H.skeleton b)
    (hA : TaggedArmAddress H.skeleton q c (choiceAddress D H.skeleton a))
    (hB : TaggedArmAddress H.skeleton q d (choiceAddress D H.skeleton b)) :
    let T := H.skeleton
    taggedRawFour D (A.separate a b) i j = taggedArmMomentValue D (T.level q)
      (addressMeet T (T.terminal i,1) (choiceAddress D T a))
      (addressMeet T (T.terminal j,1) (choiceAddress D T b)) False False := by
  let B := A.separate a b
  let same := sameOriginalTerminal_of_contraction
  obtain ⟨r,s,hr,hs',hF,hS,hD,_,_⟩ := hGeom.2.2.1 a b ha hb
  have h₁ l := freshExit_old_pairMeet same B _ (rankedAddress_legal ha) r hr B.first hF l
  have h₂ l := freshExit_old_pairMeet same B _ (rankedAddress_legal hb) s hs' B.second hS l
  have h₃ := (freshExit_pairMeet same B r s hF hS hD).trans
    (located_meet B _ _ (rankedAddress_legal ha) (rankedAddress_legal hb) r s hr hs')
  have h := taggedArmMoment_from_geometry hρ B i j q c d hs hc hd hne hi hj _ _
    (rankedAddress_legal ha) (rankedAddress_legal hb) hA hB h₁ h₂ h₃
  have hI : B.keep.spin i ≠ B.first := hF.1 i
  have hJ : B.keep.spin j ≠ B.second := hS.1 j
  simp only [taggedArmMomentValue,ite_eq_right hI,ite_eq_right hJ,ite_false] at h ⊢
  exact h

theorem taggedRawFour_oldPair_oneInEachArm {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q c d : Fin (H.vertices+1))
    (hs : H.skeleton.level q < 1) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (hd : d ∈ taggedVertexChildren H.skeleton q) (hne : c ≠ d)
    (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j))
    (a b : Fin k) (hab : a ≠ b)
    (hA : TaggedArmAddress H.skeleton q c (H.skeleton.terminal a,1))
    (hB : TaggedArmAddress H.skeleton q d (H.skeleton.terminal b,1)) :
    let T := H.skeleton
    taggedRawFour D (A.oldPair a b hab) i j = taggedArmMomentValue D (T.level q)
      (addressMeet T (T.terminal i,1) (T.terminal a,1))
      (addressMeet T (T.terminal j,1) (T.terminal b,1)) (i = a) (j = b) := by
  let T := H.skeleton
  let B := A.oldPair a b hab
  let same := sameOriginalTerminal_of_contraction
  obtain ⟨hF,hS,_,_⟩ := hGeom.1 a b hab
  change B.first = B.keep.spin a at hF
  change B.second = B.keep.spin b at hS
  have hOld (l m : Fin k) :
      pairMeet B.after.original (B.keep.spin l,B.keep.spin m) =
        addressMeet T (T.terminal l,1) (T.terminal m,1) :=
    (pairMeet_keep same B l m).trans (same H.vertices k T H.original ⟨H.contraction⟩ l m)
  have hFirst (l : Fin k) :
      pairMeet B.after.original (B.keep.spin l,B.first) =
        addressMeet T (T.terminal l,1) (T.terminal a,1) := by rw [hF]; exact hOld l a
  have hSecond (l : Fin k) :
      pairMeet B.after.original (B.keep.spin l,B.second) =
        addressMeet T (T.terminal l,1) (T.terminal b,1) := by rw [hS]; exact hOld l b
  have hPair : pairMeet B.after.original (B.first,B.second) =
      addressMeet T (T.terminal a,1) (T.terminal b,1) := by rw [hF,hS]; exact hOld a b
  have h := taggedArmMoment_from_geometry hρ B i j q c d hs hc hd hne hi hj _ _
      (Or.inl (T.ends a).symm) (Or.inl (T.ends b).symm) hA hB hFirst hSecond hPair
  have hl : (B.keep.spin i = B.first) ↔ i = a := by rw [hF]; exact B.keep.spin_injective.eq_iff
  have hr : (B.keep.spin j = B.second) ↔ j = b := by rw [hS]; exact B.keep.spin_injective.eq_iff
  exact h.trans (taggedArmMomentValue_congr hl hr)

theorem taggedRawFour_oldFresh_oneInEachArm {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (q c d : Fin (H.vertices+1))
    (hs : H.skeleton.level q < 1) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (hd : d ∈ taggedVertexChildren H.skeleton q) (hne : c ≠ d)
    (hi : onAncestry H.skeleton c (H.skeleton.terminal i))
    (hj : onAncestry H.skeleton d (H.skeleton.terminal j))
    (a : Fin k) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (hA : TaggedArmAddress H.skeleton q c (H.skeleton.terminal a,1))
    (hB : TaggedArmAddress H.skeleton q d (choiceAddress D H.skeleton b)) :
    let T := H.skeleton
    taggedRawFour D (A.oldFresh a b) i j = taggedArmMomentValue D (T.level q)
      (addressMeet T (T.terminal i,1) (T.terminal a,1))
      (addressMeet T (T.terminal j,1) (choiceAddress D T b)) (i = a) False := by
  let T := H.skeleton
  let B := A.oldFresh a b
  let same := sameOriginalTerminal_of_contraction
  obtain ⟨z,hZ,hF,hS,_,_⟩ := hGeom.2.1 a b hb
  change B.first = B.keep.spin a at hF
  have hFirst (l : Fin k) : pairMeet B.after.original (B.keep.spin l,B.first) =
      addressMeet T (T.terminal l,1) (T.terminal a,1) := by
    rw [hF]
    exact (pairMeet_keep same B l a).trans (same H.vertices k T H.original ⟨H.contraction⟩ l a)
  have hSecond (l : Fin k) : pairMeet B.after.original (B.keep.spin l,B.second) =
      addressMeet T (T.terminal l,1) (choiceAddress D T b) :=
    freshExit_old_pairMeet same B _ (rankedAddress_legal hb) z hZ B.second hS l
  have hPair : pairMeet B.after.original (B.first,B.second) =
      addressMeet T (T.terminal a,1) (choiceAddress D T b) := by rw [hF]; exact hSecond a
  have h := taggedArmMoment_from_geometry hρ B i j q c d hs hc hd hne hi hj _ _
      (Or.inl (T.ends a).symm) (rankedAddress_legal hb) hA hB hFirst hSecond hPair
  have hl : (B.keep.spin i = B.first) ↔ i = a := by rw [hF]; exact B.keep.spin_injective.eq_iff
  have hJ : B.keep.spin j ≠ B.second := hS.1 j
  exact h.trans (taggedArmMomentValue_congr hl ⟨hJ,False.elim⟩)

end SKUpper.Route
