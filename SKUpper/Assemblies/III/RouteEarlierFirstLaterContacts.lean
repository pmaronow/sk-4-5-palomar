module
public import SKUpper.Assemblies.III.RouteEarlierFirstCurrentContacts
public import SKUpper.Assemblies.III.RouteEarlierFirstPayoffContacts
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterSubtree
import all SKUpper.Assemblies.III.RouteEarlierFirstCurrentContacts
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterTagCrop
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

public section
noncomputable section

open MeasureTheory Set SKUpper.Marked FourPapersCommon
open scoped Classical

namespace SKUpper.Route.EarlierFirstLaterContacts

open EarlierFirstLaterSubtree (KeptLaterSubtree kept_ancestry)
open EarlierFirstLaterRankLaw (laterRanks keepRank)
open EarlierFirstLaterSignedRows (keptMove)
open EarlierFirstEndpointContacts (keptRank_legal_point)
open EarlierFirstCurrentContacts (OnLaterCurrent currentNames legal_keptMove_of_laterCurrent)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

private theorem keptRank_mem_laterRanks {D : Trial} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) {t : Fin (H.vertices+1)} {a : AddressChoice H.vertices}
    (ha : a ∈ laterRanks D H.skeleton t) :
    keepRank B a ∈ laterRanks D B.after.skeleton (B.keep.vertex t) := by
  cases a with
  | inl i =>
    change onAncestry H.skeleton t i ∧ H.skeleton.level t ≤ H.skeleton.level i at ha
    exact ⟨(kept_ancestry B t i).2 ha.1, by
      change B.after.skeleton.level (B.keep.vertex t) ≤ B.after.skeleton.level (B.keep.vertex i)
      rw [keep_level B.keep t,keep_level B.keep i]
      exact ha.2⟩
  | inr a =>
    change onAncestry H.skeleton t a.1 ∧ H.skeleton.level t ≤ freeQuantile D a.2 at ha
    exact ⟨(kept_ancestry B t a.1).2 ha.1, by
      change B.after.skeleton.level (B.keep.vertex t) ≤ freeQuantile D a.2
      rw [keep_level B.keep t]
      exact ha.2⟩

theorem oldTerminal_descends {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {t : Fin (H.vertices+1)} {i : Fin k}
    (hi : onAncestry H.skeleton t (H.skeleton.terminal i)) :
    onAncestry B.after.skeleton (B.keep.vertex t) (B.after.skeleton.terminal (B.keep.spin i)) := by
  rw [← B.keep.terminals]
  exact (kept_ancestry B t (H.skeleton.terminal i)).2 hi

private theorem freshTerminal_descends {D : Trial} {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) {t : Fin (H.vertices+1)} (E : AddressedAppend B.after)
    {a : AddressChoice H.vertices} (ha : a ∈ laterRanks D H.skeleton t)
    (hl : legalChoice D B.after.skeleton (keepRank B a))
    {u : Fin (E.after.vertices+1)} {i : Fin E.arity}
    (hLoc : Located E (choiceAddress D B.after.skeleton (keepRank B a)) u)
    (hExit : FreshExit E u i) :
    onAncestry E.after.skeleton (E.keep.vertex (B.keep.vertex t)) (E.after.skeleton.terminal i) := by
  have h := (located_ancestry (Or.inl rfl) (legal_choice_addr hl)
      (E.keep.keep_vertex (B.keep.vertex t)) hLoc).2
    (keptRank_mem_laterRanks B ha)
  rcases fresh_exit_at E hExit with e | ⟨_,e,_⟩
  · rwa [e]
  · exact anc_trans E.after.skeleton h (e ▸ anc_parent E.after.skeleton _)

theorem laterCurrent_descends {D : Trial} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {t : Fin (H.vertices+1)} (hB : KeptLaterSubtree B t)
    {S : AddressedSource D B.after} (gS : CanonicalAppendGeometry S)
    (m : WithinMove H.vertices k) (hm : legalMove D H.skeleton m)
    (ht : OnLaterCurrent (D := D) H t m) :
    let E := (keptMove B m).apply S
    onAncestry E.after.skeleton (E.keep.vertex (B.keep.vertex t)) (E.after.skeleton.terminal E.first) ∧
      onAncestry E.after.skeleton (E.keep.vertex (B.keep.vertex t)) (E.after.skeleton.terminal E.second) := by
  intro E
  cases m with
  | oldPair i j hn =>
    obtain ⟨hi,hj,_,_⟩ := gS.1 (B.keep.spin i) (B.keep.spin j) (fun e => hn (B.keep.spin_injective e))
    change E.first = E.keep.spin (B.keep.spin i) at hi
    change E.second = E.keep.spin (B.keep.spin j) at hj
    rw [hi,hj]
    exact ⟨oldTerminal_descends E (oldTerminal_descends B ht.1),oldTerminal_descends E (oldTerminal_descends B ht.2)⟩
  | oldFresh i a =>
    have hl := (keptRank_legal_point hB a hm ht.2).1
    obtain ⟨u,hu,hi,hExit,_,_⟩ := gS.2.1 (B.keep.spin i) (keepRank B a) hl
    change E.first = E.keep.spin (B.keep.spin i) at hi
    rw [hi]
    exact ⟨oldTerminal_descends E (oldTerminal_descends B ht.1),freshTerminal_descends B E ht.2 hl hu hExit⟩
  | separate a b =>
    have ha := (keptRank_legal_point hB a hm.1 ht.1).1
    have hb := (keptRank_legal_point hB b hm.2 ht.2).1
    obtain ⟨u,v,hu,hv,ex,ey,_,_,_⟩ := gS.2.2.1 (keepRank B a) (keepRank B b) ha hb
    exact ⟨freshTerminal_descends B E ht.1 ha hu ex,freshTerminal_descends B E ht.2 hb hv ey⟩
  | same a =>
    have ha := (keptRank_legal_point hB a hm ht).1
    obtain ⟨u,hu,ex,ey,_,_,_⟩ := gS.2.2.2.1 (keepRank B a) ha
    exact ⟨freshTerminal_descends B E ht ha hu ex,freshTerminal_descends B E ht ha hu ey⟩
  | branch _ _ => exact ht.elim

private theorem testedVertex_of_anchored_meet {k : ℕ} (H : HistoryTree k)
    {t : Fin (H.vertices+1)} {a b : Fin k} (hA : onAncestry H.skeleton t (H.skeleton.terminal a))
    (hMeet : pairMeet H.original (a,b) = H.skeleton.level t) :
    H.testedVertex (a,b) = t := by
  let T := H.skeleton
  let x := H.testedVertex (a,b)
  have hX : onAncestry T x (T.terminal a) := (commonPoint_ancestry H a b).1
  have hx : T.level x = T.level t := (testedVertex_level H (a,b)).trans hMeet
  by_contra ne
  rcases anc_linear T hX hA with h | h
  · exact (anc_lt T h ne).ne hx
  · exact (anc_lt T h (Ne.symm ne)).ne hx.symm

private theorem tag_iff_anchored_meet {k : ℕ} (H : HistoryTree k)
    {t : Fin (H.vertices+1)} {a b : Fin k} (hA : onAncestry H.skeleton t (H.skeleton.terminal a))
    (hOrig : originalMark H t) (r : Level) (he : H.skeleton.level t = r) :
    atOriginalTag H (a,b) r ↔ pairMeet H.original (a,b) = r := by
  refine ⟨And.left,fun h => ⟨h,(isOriginal_iff H a b).2 ?_⟩⟩
  change originalMark H (H.testedVertex (a,b))
  rw [testedVertex_of_anchored_meet H hA (h.trans he.symm)]
  exact hOrig

private theorem originalMark_of_kept {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (g : CanonicalAppendGeometry S)
    (m : WithinMove H.vertices k) (h : legalMove D H.skeleton m)
    {a : Fin (H.vertices+1)} (ha : originalMark H a) :
    originalMark (m.apply S).after ((m.apply S).keep.vertex a) := by
  obtain ⟨_,hm,hr⟩ := EarlierFirstLaterTagCrop.rankedAppendMarks g m h
  exact (mark_transport _ hm hr _).2 ⟨a,rfl,ha⟩

theorem pairMeet_eq_of_common_later_ancestor {k : ℕ} (H : HistoryTree k)
    {a b c : Fin k} {t : Fin (H.vertices+1)}
    (hA : onAncestry H.skeleton t (H.skeleton.terminal a))
    (hB : onAncestry H.skeleton t (H.skeleton.terminal b))
    (hBefore : pairMeet H.original (a,c) < H.skeleton.level t) :
    pairMeet H.original (b,c) = pairMeet H.original (a,c) := by
  let T := H.skeleton
  let x := H.testedVertex (a,c)
  let y := H.testedVertex (b,c)
  have hX : onAncestry T x (T.terminal a) ∧ onAncestry T x (T.terminal c) :=
    commonPoint_ancestry H a c
  have hY : onAncestry T y (T.terminal b) ∧ onAncestry T y (T.terminal c) :=
    commonPoint_ancestry H b c
  have hx : T.level x < T.level t := (testedVertex_level H (a,c)) ▸ hBefore
  have hxt : onAncestry T x t := (anc_linear T hX.1 hA).resolve_right
    fun e => hx.not_ge (anc_levels T e)
  have hyt : onAncestry T y t := by
    apply (anc_linear T hY.1 hB).resolve_right
    intro e
    have h := commonPoint_max H hA (anc_trans T e hY.2)
    rw [commonPoint_time] at h
    exact hBefore.not_ge h
  apply le_antisymm
  · have h := commonPoint_max H (anc_trans T hyt hA) hY.2
    rw [commonPoint_time] at h
    exact (testedVertex_level H (b,c)).symm ▸ h
  · have h := commonPoint_max H (anc_trans T hxt hB) hX.2
    rw [commonPoint_time] at h
    exact (testedVertex_level H (a,c)).symm ▸ h

end SKUpper.Route.EarlierFirstLaterContacts
