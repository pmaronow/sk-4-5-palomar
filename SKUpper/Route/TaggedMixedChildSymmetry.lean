module
public import SKUpper.Route.TaggedMixedChildEmptyFresh
public import SKUpper.Route.TaggedMixedChildRankSections
import all SKUpper.Route.TaggedMixedChildEmptyFresh
import all SKUpper.Route.TaggedMixedChildCommon
import all SKUpper.Route.TaggedMixedChildRankSections
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open FourPapersCommon QuantitativePaper
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace SKUpper.Route

open private addressMeet_comm from SKUpper.Route.TaggedMixedChildCommon
open private twoEndpointMoment_meets rankedAddress_legal from SKUpper.Route.TaggedMixedChildEmptyFresh
open private freshExit_old_pairMeet freshExit_pairMeet located_meet pairMeet_keep nativeMeet_comm
    from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

theorem taggedRawFour_oldPair_swap {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j a b : Fin k) (hab : a ≠ b) :
    taggedRawFour D (A.oldPair a b hab) i j =
      taggedRawFour D (A.oldPair b a hab.symm) i j := by
  let U := A.oldPair a b hab
  let V := A.oldPair b a hab.symm
  let e : Fin k ↪ Fin U.arity := ⟨U.keep.spin,U.keep.spin_injective⟩
  let f : Fin k ↪ Fin V.arity := ⟨V.keep.spin,V.keep.spin_injective⟩
  let same := sameOriginalTerminal_of_contraction
  let F (σ : Fin k → Configuration 1) :=
    (Paper.spinSign (σ i 0) * Paper.spinSign (σ j 0)) *
    (Paper.spinSign (σ a 0) * Paper.spinSign (σ b 0))
  have h := taggedScalarSelectedMoment_congr_of_meets D hρ U.after.original V.after.original
    e f (Nat.zero_lt_of_lt i.isLt)
    (fun x y => (pairMeet_keep same U x y).trans (pairMeet_keep same V x y).symm) F
  obtain ⟨hU₀,hU₁,_,_⟩ := hGeom.1 a b hab
  obtain ⟨hV₀,hV₁,_,_⟩ := hGeom.1 b a hab.symm
  change taggedRawFour D U i j = taggedRawFour D V i j
  calc
    _ = taggedScalarSpinMoment D U.after.original (fun σ => F (σ ∘ e)) := by
      change U.first = U.keep.spin a at hU₀
      change U.second = U.keep.spin b at hU₁
      simp only [taggedRawFour,hU₀,hU₁]; rfl
    _ = taggedScalarSpinMoment D V.after.original (fun σ => F (σ ∘ f)) := h
    _ = _ := by
      change V.first = V.keep.spin b at hV₀
      change V.second = V.keep.spin a at hV₁
      unfold taggedRawFour
      rw [hV₀,hV₁]
      congr 1
      funext σ
      change (Paper.spinSign (σ (V.keep.spin i) 0) * Paper.spinSign (σ (V.keep.spin j) 0)) *
        (Paper.spinSign (σ (V.keep.spin a) 0) * Paper.spinSign (σ (V.keep.spin b) 0)) = _
      rw [mul_comm (Paper.spinSign (σ (V.keep.spin a) 0))
        (Paper.spinSign (σ (V.keep.spin b) 0))]

theorem taggedRawFour_separate_swap {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    {H : HistoryTree k} (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (a b : AddressChoice H.vertices)
    (ha : legalChoice D H.skeleton a) (hb : legalChoice D H.skeleton b) :
    taggedRawFour D (A.separate a b) i j = taggedRawFour D (A.separate b a) i j := by
  let T := H.skeleton
  let U := A.separate a b
  let V := A.separate b a
  let x := choiceAddress D T a
  let y := choiceAddress D T b
  let same := sameOriginalTerminal_of_contraction
  obtain ⟨r,s,hR,hS,hA,hB,hD,_,_⟩ := hGeom.2.2.1 a b ha hb
  obtain ⟨p,t,hP,hT,hB',hA',hD',_,_⟩ := hGeom.2.2.1 b a hb ha
  have hx : legalAddress T x := rankedAddress_legal ha
  have hy : legalAddress T y := rankedAddress_legal hb
  have hPair : pairMeet U.after.original (U.first,U.second) =
      pairMeet V.after.original (V.second,V.first) := by
    calc
      _ = addressMeet T x y :=
        (freshExit_pairMeet same U r s hA hB hD).trans (located_meet U _ _ hx hy r s hR hS)
      _ = addressMeet T y x := addressMeet_comm T x y
      _ = pairMeet V.after.original (V.first,V.second) :=
        ((freshExit_pairMeet same V p t hB' hA' hD').trans
          (located_meet V _ _ hy hx p t hP hT)).symm
      _ = _ := nativeMeet_comm same V.after _ _
  have hMeetA l : pairMeet U.after.original (U.keep.spin l,U.first) =
      pairMeet V.after.original (V.keep.spin l,V.second) :=
    (freshExit_old_pairMeet same U _ hx r hR U.first hA l).trans
      (freshExit_old_pairMeet same V _ hx t hT V.second hA' l).symm
  have hMeetB l : pairMeet U.after.original (U.keep.spin l,U.second) =
      pairMeet V.after.original (V.keep.spin l,V.first) :=
    (freshExit_old_pairMeet same U _ hy s hS U.second hB l).trans
      (freshExit_old_pairMeet same V _ hy p hP V.first hB' l).symm
  let e := Function.Embedding.refl (Fin k)
  let F (σ : Fin (k+2) → Configuration 1) :=
    (Paper.spinSign (σ i.succ.succ 0) * Paper.spinSign (σ j.succ.succ 0)) *
    (Paper.spinSign (σ 0 0) * Paper.spinSign (σ (Fin.succ 0) 0))
  have h := twoEndpointMoment_meets hρ U V U.first U.second V.second V.first e U.distinct
    (Ne.symm V.distinct) (fun l => hA.1 l) (fun l => hB.1 l) (fun l => hA'.1 l) (fun l => hB'.1 l)
    hPair hMeetA hMeetB F
  change taggedRawFour D U i j = taggedRawFour D V i j
  calc
    _ = taggedTwoEndpointMoment D U U.first U.second e F := rfl
    _ = taggedTwoEndpointMoment D V V.second V.first e F := h
    _ = _ := by
      unfold taggedTwoEndpointMoment taggedRawFour
      congr 1
      funext σ
      change (Paper.spinSign (σ (V.keep.spin i) 0) * Paper.spinSign (σ (V.keep.spin j) 0)) *
        (Paper.spinSign (σ V.second 0) * Paper.spinSign (σ V.first 0)) = _
      rw [mul_comm (Paper.spinSign (σ V.second 0)) (Paper.spinSign (σ V.first 0))]

end SKUpper.Route
