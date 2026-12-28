module
public import SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
public import SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
public import SKUpper.Assemblies.III.ReservedPrivateForkChargeV6
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import all SKUpper.Assemblies.III.PairedReservedFreshV6
import all SKUpper.Marked.ComparisonJetMass
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Route.CubicSite

open PrivateForkGeometry (withinMoveSectionTestsV6)
open private abs_withinMoveIntegral from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
open private ReservedClassSeven.withinMoveIntegral_add_of_ae
  from SKUpper.Assemblies.III.PairedReservedFreshV6
open private comparison_abs_integral_le from SKUpper.Marked.ComparisonJetMass

set_option backward.isDefEq.respectTransparency false

theorem withinMoveIntegral_sub {D : Trial} {k : ℕ} (H : HistoryTree k)
    {f g : WithinMove H.vertices k → ℝ}
    (hf : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 f))
    (hg : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 g)) :
    withinMoveIntegral (D := D) H f - withinMoveIntegral (D := D) H g =
      withinMoveIntegral (D := D) H (fun u => f u - g u) := by
  have hsub : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 fun u => f u - g u) := by
    refine ⟨fun i => (hf.1 i).sub (hg.1 i), hf.2.1.sub hg.2.1, ?_, ?_, integrable_zero _ _ _⟩
    · exact (hf.2.2.1.sub hg.2.2.1).congr (.of_forall fun a => (mul_sub _ _ _).symm)
    · apply (hf.2.2.2.1.sub hg.2.2.2.1).congr
      refine .of_forall fun z => ?_
      dsimp only [withinMoveSectionTestsV6, Pi.sub_apply]
      split_ifs <;> simp
  have h := ReservedClassSeven.withinMoveIntegral_add_of_ae H hsub hg
    (ReservedClassSeven.WithinMarkedRowsAEV6.of_forall (H := H)
      (show ∀ u, f u = (f u - g u) + g u from fun u => (sub_add_cancel _ _).symm))
  exact (eq_sub_of_add_eq h.symm).symm

theorem abs_withinMoveIntegral_sub_le {D : Trial} {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    {f g : WithinMove H.vertices k → ℝ}
    (hf : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 f))
    (hg : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 g))
    {M : ℝ} (hM : 0 ≤ M) (h : PairedSiteWithinMoveAEV6 D H (fun u => |f u - g u| ≤ M)) :
    |withinMoveIntegral (D := D) H f - withinMoveIntegral (D := D) H g| ≤
      (4 * (k : ℝ)^2 + 2 * k + 1) * M := by
  rw [withinMoveIntegral_sub H hf hg]
  exact abs_withinMoveIntegral H hk _ M hM h

private theorem splitEvaluationFor_eq {D : Trial} (X : SplitRawTreeTest D)
    (S : AddressedSource D X.history) (c : Fin 2) (full : Bool)
    (receive : List (SplitRawTreeTest D) → ℝ) :
    splitEvaluationFor X S c full receive =
      withinMoveIntegral (D := D) X.history (fun u => receive [X.insert (u.apply S) c full]) +
      D.s * ∫ w, receive [X, splitIndependentRawTest D (S.independent w) c full] ∂freeRanks D.s := by
  simp only [splitEvaluationFor, withinMoveIntegral, rankedSourceEvaluation, WithinMove.apply,
    integral_zero, mul_zero, add_zero]

theorem abs_splitEvaluationFor_sub_le {D : Trial} {k : ℕ} (H : HistoryTree k)
    (S : AddressedSource D H) (c : Fin 2) (scalar rest full : SourceTest D k)
    (receiveRest receiveFull : List (SplitRawTreeTest D) → ℝ) (hk : 0 < k)
    {M : ℝ} (hM : 0 ≤ M)
    (restSections : RankedSourceIntegrable D H.skeleton
      (activeSplitTestsV3 ⟨k,H,scalar,rest⟩ S c false receiveRest))
    (fullSections : RankedSourceIntegrable D H.skeleton
      (activeSplitTestsV3 ⟨k,H,scalar,full⟩ S c true receiveFull))
    (connected : PairedSiteWithinMoveAEV6 D H (fun u =>
      |receiveRest [(SplitRawTreeTest.mk k H scalar rest).insert (u.apply S) c false] -
        receiveFull [(SplitRawTreeTest.mk k H scalar full).insert (u.apply S) c true]| ≤ M))
    (independent : ∀ᵐ w ∂freeRanks D.s,
      |receiveRest [⟨k,H,scalar,rest⟩, splitIndependentRawTest D (S.independent w) c false] -
        receiveFull [⟨k,H,scalar,full⟩, splitIndependentRawTest D (S.independent w) c true]| ≤ M) :
    |splitEvaluationFor ⟨k,H,scalar,rest⟩ S c false receiveRest -
      splitEvaluationFor ⟨k,H,scalar,full⟩ S c true receiveFull| ≤
      (4 * (k : ℝ)^2 + 2 * k + 2) * M := by
  let X : SplitRawTreeTest D := ⟨k,H,scalar,rest⟩
  let Y : SplitRawTreeTest D := ⟨k,H,scalar,full⟩
  let f := fun u : WithinMove H.vertices k => receiveRest [X.insert (u.apply S) c false]
  let g := fun u : WithinMove H.vertices k => receiveFull [Y.insert (u.apply S) c true]
  let F := fun w => receiveRest [X,splitIndependentRawTest D (S.independent w) c false]
  let G := fun w => receiveFull [Y,splitIndependentRawTest D (S.independent w) c true]
  have hf : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 f) :=
    ⟨restSections.1,restSections.2.1,restSections.2.2.1,restSections.2.2.2.1,integrable_zero _ _ _⟩
  have hg : RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 g) :=
    ⟨fullSections.1,fullSections.2.1,fullSections.2.2.1,fullSections.2.2.2.1,integrable_zero _ _ _⟩
  have hc := abs_withinMoveIntegral_sub_le H hk hf hg hM connected
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  have hi : |(∫ w, F w ∂ν) - ∫ w, G w ∂ν| ≤ M := by
    have hF : Integrable F ν := restSections.2.2.2.2
    have hG : Integrable G ν := fullSections.2.2.2.2
    rw [← integral_sub hF hG]
    let P (w : ℝ) := if |F w - G w| ≤ M then F w - G w else 0
    have hP : ∀ w, |P w| ≤ M := fun w => by
      by_cases hw : |F w - G w| ≤ M <;> simp [P,hw,hM]
    have eq : (fun w => F w - G w) =ᵐ[ν] P :=
      independent.mono fun w hw => (ite_eq_left hw).symm
    rw [integral_congr_ae eq]
    simpa only [mul_one] using comparison_abs_integral_le hM (Marked.freeRanks_real_univ_le D) hP
  rw [splitEvaluationFor_eq,splitEvaluationFor_eq]
  change |(withinMoveIntegral (D := D) H f + D.s * ∫ w, F w ∂ν) -
    (withinMoveIntegral (D := D) H g + D.s * ∫ w, G w ∂ν)| ≤ _
  rw [add_sub_add_comm, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos D.floorRange.1]
  have hs : D.s * |(∫ w, F w ∂ν) - ∫ w, G w ∂ν| ≤ M := by
    have hs₁ : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
    exact (mul_le_mul_of_nonneg_right hs₁ (abs_nonneg _)).trans (by simpa using hi)
  linarith

end SKUpper.Route.CubicSite
