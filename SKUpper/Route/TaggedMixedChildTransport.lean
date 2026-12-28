module
public import SKUpper.Route.TaggedMixedChildCommon
import all SKUpper.Route.TaggedMixedChildCommon
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.W.K_S_OriginalMarginalStatement_1_cc0c8ed62e5e.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import SKUpper.Marked.SubdivisionAncestry
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace SKUpper.Route

open private meet_from_parent from SKUpper.Route.TaggedMixedChildRank
open private addressMeet_comm from SKUpper.Route.TaggedMixedChildCommon
open private pruneAddresses retainedAddress retainedAddress_injective retainedAddress_level
  from SKUpper.W.K_S_OriginalMarginalStatement_1_cc0c8ed62e5e.Main
open private freshExit_old_pairMeet pairMeet_keep nativeMeet_comm
    from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

private theorem exists_taggedPrunedMeetTree {k l : ℕ} (G : OriginalTree k)
    (e : Fin l ↪ Fin k) (hl : 0 < l) :
    ∃ J : OriginalTree l, ∀ i j, pairMeet G (e i,e j) = pairMeet J (i,j) := by
  let read : Fin l → SpinAddress G.tree := G.labels ∘ e
  obtain ⟨U,P,hP⟩ := pruneAddresses G.tree (fun a => ∃ i, read i = a)
    ⟨read ⟨0,hl⟩,⟨⟨0,hl⟩,rfl⟩⟩
  have hExist (i : Fin l) : ∃ a, retainedAddress P a = read i := (hP _).mp ⟨i,rfl⟩
  choose label hLabel using hExist
  let names : Fin l ≃ SpinAddress U := Equiv.ofBijective label ⟨by
    intro i j h
    exact (G.labels.injective.comp e.injective) ((hLabel i).symm.trans ((congrArg (retainedAddress P) h).trans (hLabel j))), by
    intro a
    obtain ⟨i,hi⟩ := (hP (retainedAddress P a)).mpr ⟨a,rfl⟩
    exact ⟨i, retainedAddress_injective P ((hLabel i).trans hi)⟩⟩
  let J : OriginalTree l := ⟨G.depth,U,G.level,G.schedule,names⟩
  refine ⟨J,fun i j => ?_⟩
  change meetLevel G.level (read i) (read j) = meetLevel G.level (label i) (label j)
  rw [← hLabel i, ← hLabel j]
  unfold meetLevel
  rw [retainedAddress_level]

theorem taggedScalarSelectedMoment_congr_of_meets (D : Trial) (hρ : 0 < D.ρ) {k m l : ℕ}
    (G : OriginalTree k) (J : OriginalTree m) (e : Fin l ↪ Fin k) (f : Fin l ↪ Fin m)
    (hl : 0 < l) (hMeet : ∀ i j, pairMeet G (e i,e j) = pairMeet J (f i,f j))
    (F : (Fin l → Configuration 1) → ℝ) :
    taggedScalarSpinMoment D G (fun σ => F (σ ∘ e)) =
      taggedScalarSpinMoment D J (fun σ => F (σ ∘ f)) := by
  obtain ⟨K,hK⟩ := exists_taggedPrunedMeetTree G e hl
  exact (taggedScalarSelectedMoment_of_meets D hρ G K e hl hK F).trans
    (taggedScalarSelectedMoment_of_meets D hρ J K f hl
      (fun i j => (hMeet i j).symm.trans (hK i j)) F).symm

private theorem meet_outsideChild {v k : ℕ} (T : MarkedSkeleton v k)
    (q c : Fin (v+1)) (hc : c ∈ taggedVertexChildren T q) (j : Fin k)
    (hJ : ¬onAncestry T c (T.terminal j)) (a : TreeAddress v)
    (ha : onAncestry T c a.1) :
    addressMeet T a (T.terminal j,1) =
      addressMeet T (q,T.level q) (T.terminal j,1) := by
  have hc' : c ≠ 0 ∧ T.parent c = q := by simpa [taggedVertexChildren] using hc
  obtain ⟨hc0,hParent⟩ := hc'
  obtain ⟨i,t⟩ := a
  induction i using (measure Fin.val).wf.induction generalizing t with
  | h i ih =>
    have hi0 : i ≠ 0 := by
      intro h
      subst i
      obtain ⟨n,hn,he⟩ := ha
      exact hc0 (he.symm.trans (T.ascend_eq_root 0 n (by simp)))
    have hiJ : ¬onAncestry T i (T.terminal j) :=
      fun h => hJ (Subdivision.ancestry_trans T ha h)
    rw [meet_from_parent T j hiJ hi0]
    by_cases he : i = c
    · rw [he,hParent]
    · exact ih (T.parent i) (T.parentEarlier i hi0).1 _
        (Subdivision.ancestry_parent_of_ne T ha (Ne.symm he))

private def taggedOldFreshSelection {k n : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (e : Fin n ↪ Fin k) (hf : ∀ j, B.keep.spin (e j) ≠ B.second) :
    Fin (n+1) ↪ Fin B.arity := by
  refine ⟨Fin.cases B.second (B.keep.spin ∘ e),?_⟩
  intro a b h
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => rfl
    | succ b =>
      exact (hf b h.symm).elim
  | succ a =>
    cases b using Fin.cases with
    | zero => exact (hf a h).elim
    | succ b =>
      exact congrArg Fin.succ (e.injective (B.keep.spin_injective h))

theorem taggedOldFresh_replaceEmptyChild {D : Trial} {k n : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i : Fin k) (q c : Fin (H.vertices+1)) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (hInside : onAncestry H.skeleton c (choiceAddress D H.skeleton b).1)
    (e : Fin n ↪ Fin k)
    (hOutside : ∀ j, ¬onAncestry H.skeleton c (H.skeleton.terminal (e j)))
    (F : (Fin (n+1) → Configuration 1) → ℝ) :
    let B := A.oldFresh i b
    let C := A.oldFresh i (Sum.inl q)
    taggedScalarSpinMoment D B.after.original
      (fun σ => F (Fin.cases (σ B.second) (σ ∘ B.keep.spin ∘ e))) =
    taggedScalarSpinMoment D C.after.original
      (fun σ => F (Fin.cases (σ C.second) (σ ∘ C.keep.spin ∘ e))) := by
  let T := H.skeleton
  let B := A.oldFresh i b
  let C := A.oldFresh i (Sum.inl q)
  have hLegal : legalAddress T (choiceAddress D T b) := by
    cases b with
    | inl _ => exact Or.inl rfl
    | inr _ => exact hb.2
  have hql : legalAddress T (q,T.level q) := Or.inl rfl
  obtain ⟨j,hj,_,hB,_,_⟩ := hGeom.2.1 i b hb
  obtain ⟨l,hl,_,hC,_,_⟩ := hGeom.2.1 i (Sum.inl q) trivial
  let f := taggedOldFreshSelection B e (fun j => hB.1 (e j))
  let g := taggedOldFreshSelection C e (fun j => hC.1 (e j))
  let same := sameOriginalTerminal_of_contraction
  have hz (a : Fin n) : pairMeet B.after.original (B.keep.spin (e a),B.second) =
      pairMeet C.after.original (C.keep.spin (e a),C.second) := by
    calc
      _ = addressMeet T (T.terminal (e a),1) (choiceAddress D T b) :=
        freshExit_old_pairMeet same B _ hLegal j hj B.second hB (e a)
      _ = addressMeet T (T.terminal (e a),1) (q,T.level q) := by
        rw [addressMeet_comm T (T.terminal (e a),1) (choiceAddress D T b),
          meet_outsideChild T q c hc (e a) (hOutside a) _ hInside, addressMeet_comm T]
      _ = _ := (freshExit_old_pairMeet same C _ hql l hl C.second hC (e a)).symm
  have hDiag {r : ℕ} (G : OriginalTree r) (a : Fin r) : pairMeet G (a,a) = 1 := by
    simp [pairMeet, meetLevel, observationCommonLevel_self, G.schedule.2.1]
  have hMatch (a b : Fin (n+1)) :
      pairMeet B.after.original (f a,f b) = pairMeet C.after.original (g a,g b) := by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact (hDiag B.after.original B.second).trans (hDiag C.after.original C.second).symm
      | succ b =>
        exact (nativeMeet_comm same B.after _ _).trans
          ((hz b).trans (nativeMeet_comm same C.after _ _))
    | succ a =>
      cases b using Fin.cases with
      | zero => exact hz a
      | succ b => exact (pairMeet_keep same B _ _).trans (pairMeet_keep same C _ _).symm
  have h := taggedScalarSelectedMoment_congr_of_meets D hρ B.after.original C.after.original
    f g (Nat.succ_pos n) hMatch F
  have hRead (V : AddressedAppend H) (hn : ∀ j, V.keep.spin (e j) ≠ V.second)
      (σ : Fin V.arity → Configuration 1) :
      σ ∘ taggedOldFreshSelection V e hn =
        Fin.cases (σ V.second) (σ ∘ V.keep.spin ∘ e) := by
    funext i
    cases i using Fin.cases <;> rfl
  simpa only [f,g,hRead] using h

end SKUpper.Route
