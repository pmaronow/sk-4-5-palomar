module
public import SKUpper.Route.TaggedMixedChildTransport
import all SKUpper.Route.TaggedMixedChildTransport
import all SKUpper.Route.TaggedMixedChildCommon
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace SKUpper.Route

open private meet_outsideChild taggedOldFreshSelection from SKUpper.Route.TaggedMixedChildTransport
open private addressMeet_comm from SKUpper.Route.TaggedMixedChildCommon
open private rank_ae_legal from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private freshExit_old_pairMeet pairMeet_keep nativeMeet_comm
    from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

def taggedSecondSelectedMoment {k n : ℕ} (D : Trial) {H : HistoryTree k}
    (B : AddressedAppend H) (e : Fin n ↪ Fin k)
    (F : (Fin (n+1) → Configuration 1) → ℝ) : ℝ :=
  taggedScalarSpinMoment D B.after.original
    (fun σ => F (Fin.cases (σ B.second) (σ ∘ B.keep.spin ∘ e)))

theorem taggedOldPair_replaceEmptyChild {D : Trial} {k n : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i j : Fin k) (hij : i ≠ j)
    (q c : Fin (H.vertices+1)) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (hInside : onAncestry H.skeleton c (H.skeleton.terminal j))
    (e : Fin n ↪ Fin k)
    (hOutside : ∀ a, ¬onAncestry H.skeleton c (H.skeleton.terminal (e a)))
    (F : (Fin (n+1) → Configuration 1) → ℝ) :
    taggedSecondSelectedMoment D (A.oldPair i j hij) e F =
      taggedSecondSelectedMoment D (A.oldFresh i (Sum.inl q)) e F := by
  let T := H.skeleton
  let B := A.oldPair i j hij
  let C := A.oldFresh i (Sum.inl q)
  obtain ⟨_,hSecond,_,_⟩ := hGeom.1 i j hij
  obtain ⟨l,hl,_,hC,_,_⟩ := hGeom.2.1 i (Sum.inl q) trivial
  have has : ∀ a, e a ≠ j := fun a he => hOutside a (he ▸ hInside)
  have oldInj : ∀ a, B.keep.spin (e a) ≠ B.second := by
    intro a he
    exact has a (B.keep.spin_injective (he.trans hSecond))
  let left := taggedOldFreshSelection B e oldInj
  let right := taggedOldFreshSelection C e (fun j => hC.1 (e j))
  let same := sameOriginalTerminal_of_contraction
  have hPair (a : Fin n) : pairMeet B.after.original (B.keep.spin (e a),B.second) =
      pairMeet C.after.original (C.keep.spin (e a),C.second) := by
    have hql : legalAddress T (q,T.level q) := Or.inl rfl
    calc
      _ = pairMeet B.after.original (B.keep.spin (e a),B.keep.spin j) :=
        congrArg (fun y => pairMeet B.after.original (B.keep.spin (e a),y)) hSecond
      _ = pairMeet H.original (e a,j) := pairMeet_keep same B (e a) j
      _ = addressMeet T (T.terminal (e a),1) (T.terminal j,1) :=
        same H.vertices k T H.original ⟨H.contraction⟩ (e a) j
      _ = addressMeet T (T.terminal (e a),1) (q,T.level q) := by
        rw [addressMeet_comm T (T.terminal (e a),1) (T.terminal j,1),
          meet_outsideChild T q c hc (e a) (hOutside a) _ hInside, addressMeet_comm T]
      _ = _ := (freshExit_old_pairMeet same C _ hql l hl C.second hC (e a)).symm
  have hDiag {r : ℕ} (G : OriginalTree r) (a : Fin r) : pairMeet G (a,a) = 1 := by
    simp [pairMeet, meetLevel, observationCommonLevel_self, G.schedule.2.1]
  have hMeet (a b : Fin (n+1)) :
      pairMeet B.after.original (left a,left b) = pairMeet C.after.original (right a,right b) := by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact (hDiag B.after.original B.second).trans (hDiag C.after.original C.second).symm
      | succ b =>
        exact (nativeMeet_comm same B.after _ _).trans
          ((hPair b).trans (nativeMeet_comm same C.after _ _))
    | succ a =>
      cases b using Fin.cases with
      | zero => exact hPair a
      | succ b => exact (pairMeet_keep same B _ _).trans (pairMeet_keep same C _ _).symm
  have h := taggedScalarSelectedMoment_congr_of_meets D hρ B.after.original C.after.original
    left right (Nat.succ_pos n) hMeet F
  have hRead₀ (σ : Fin B.arity → Configuration 1) :
      σ ∘ left = Fin.cases (σ B.second) (σ ∘ B.keep.spin ∘ e) := by
    funext a
    cases a using Fin.cases <;> rfl
  have hRead₁ (σ : Fin C.arity → Configuration 1) :
      σ ∘ right = Fin.cases (σ C.second) (σ ∘ C.keep.spin ∘ e) := by
    funext a
    cases a using Fin.cases <;> rfl
  simpa only [taggedSecondSelectedMoment,hRead₀,hRead₁] using h

theorem taggedFixedOld_emptyChildRanking {D : Trial} {k n : ℕ} {H : HistoryTree k}
    (hρ : 0 < D.ρ) (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A)
    (i : Fin k) (q c : Fin (H.vertices+1)) (hc : c ∈ taggedVertexChildren H.skeleton q)
    (hi : ¬onAncestry H.skeleton c (H.skeleton.terminal i))
    (e : Fin n ↪ Fin k)
    (hOutside : ∀ a, ¬onAncestry H.skeleton c (H.skeleton.terminal (e a)))
    (F : (Fin (n+1) → Configuration 1) → ℝ) :
    let T := H.skeleton
    (∑ j : Fin k, if hj : i ≠ j then
      if onAncestry T c (T.terminal j) then taggedSecondSelectedMoment D (A.oldPair i j hj) e F else 0
      else 0) -
    (∫ b, if onAncestry T c (choiceAddress D T b).1 then
      taggedSecondSelectedMoment D (A.oldFresh i b) e F else 0 ∂addressRankMeasure D T) =
    cdf D (T.level q) * taggedSecondSelectedMoment D (A.oldFresh i (Sum.inl q)) e F := by
  let T := H.skeleton
  let S := taggedSecondSelectedMoment D (A.oldFresh i (Sum.inl q)) e F
  let E := fun (a : TreeAddress H.vertices) => if onAncestry T c a.1 then (1 : ℝ) else 0
  have hParent : c ≠ 0 ∧ T.parent c = q := by simpa [T,taggedVertexChildren] using hc
  have hOld (j : Fin k) : (if hj : i ≠ j then
      if onAncestry T c (T.terminal j) then taggedSecondSelectedMoment D (A.oldPair i j hj) e F else 0
      else 0) = S * E (T.terminal j,1) := by
    by_cases h : onAncestry T c (T.terminal j)
    · have hij : i ≠ j := fun he => hi (he ▸ h)
      simp only [dite_eq_left hij, E, h, ite_true, mul_one]
      exact taggedOldPair_replaceEmptyChild hρ A hGeom i j hij q c hc h e hOutside F
    · by_cases he : i = j <;> simp [E,he,h]
  have hRank : ∀ᵐ b ∂addressRankMeasure D T,
      (if onAncestry T c (choiceAddress D T b).1 then taggedSecondSelectedMoment D (A.oldFresh i b) e F
        else 0) = S * E (choiceAddress D T b) := by
    filter_upwards [rank_ae_legal D T] with b hb
    by_cases h : onAncestry T c (choiceAddress D T b).1
    · simp only [E,h,ite_true,mul_one]
      exact taggedOldFresh_replaceEmptyChild hρ A hGeom i q c hc b hb h e hOutside F
    · simp [E,h]
  have hMass := taggedChildAddressDifference D T c hParent.1
  change (∑ j : Fin k, E (T.terminal j,1)) -
      (∫ b, E (choiceAddress D T b) ∂addressRankMeasure D T) =
      cdf D (T.level (T.parent c)) at hMass
  dsimp only
  calc
    _ = (∑ j : Fin k, S * E (T.terminal j,1)) -
        (∫ b, S * E (choiceAddress D T b) ∂addressRankMeasure D T) :=
      congrArg₂ (· - ·) (Finset.sum_congr rfl (fun j _ => hOld j)) (integral_congr_ae hRank)
    _ = S * ((∑ j : Fin k, E (T.terminal j,1)) -
        (∫ b, E (choiceAddress D T b) ∂addressRankMeasure D T)) := by
      rw [← Finset.mul_sum, integral_const_mul, ← mul_sub]
    _ = _ := by
      rw [hMass,hParent.2]
      exact mul_comm _ _

end SKUpper.Route
