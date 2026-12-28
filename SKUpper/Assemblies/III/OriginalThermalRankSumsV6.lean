module
public import SKUpper.Assemblies.III.CrossedReuseRanks
public import SKUpper.MarkedAdapters.SingleForkMaskedBoundsV4

@[expose] public section
noncomputable section

open MeasureTheory Set QuantitativeFollowup
open scoped Classical

namespace SKUpper

theorem withinMoveIntegral_congr_legalV6 {D : Trial} {k : ℕ} {H : HistoryTree k} (hk : 0 < k)
    (F G : WithinMove H.vertices k → ℝ) (h : ∀ u, legalMove D H.skeleton u → F u = G u) :
    withinMoveIntegral (D := D) H F = withinMoveIntegral (D := D) H G := by
  classical
  let μ := addressRankMeasure D H.skeleton
  have ha : ∀ᵐ a ∂μ, legalChoice D H.skeleton a := (addressRankMeasureLaw D H.vertices k H.skeleton hk).2.1
  have hOld (i j : Fin k) : (if hne : i ≠ j then F (.oldPair i j hne) else 0) =
      (if hne : i ≠ j then G (.oldPair i j hne) else 0) := by
    by_cases hne : i ≠ j
    · simpa only [dite_eq_left hne] using h (.oldPair i j hne) trivial
    · simp only [dite_eq_right hne]
  have hFresh (i : Fin k) : (∫ a, F (.oldFresh i a) ∂μ) = ∫ a, G (.oldFresh i a) ∂μ :=
    integral_congr_ae (ha.mono fun a hA => h (.oldFresh i a) hA)
  have hSep : (∫ a, ∫ b, F (.separate a b) ∂μ ∂μ) = ∫ a, ∫ b, G (.separate a b) ∂μ ∂μ := by
    apply integral_congr_ae
    exact ha.mono fun a hA => integral_congr_ae (ha.mono fun b hB => h (.separate a b) ⟨hA, hB⟩)
  have hSame : (∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (.same a) ∂μ) =
      ∫ a, cdf D (choiceAddress D H.skeleton a).2 * G (.same a) ∂μ :=
    integral_congr_ae (ha.mono fun a hA => congrArg (cdf D (choiceAddress D H.skeleton a).2 * ·)
      (h (.same a) hA))
  have hBranch : (∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
      F (.branch a w) ∂freeRanks D.s) ∂μ) =
      ∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
        G (.branch a w) ∂freeRanks D.s) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ha] with a hA
    let S := {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
    have hs : MeasurableSet S :=
      parisiFreeQuantile_measurable D.profile.val D.s (measurableSet_Ioi : MeasurableSet (Ioi _))
    have hw : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1 - D.s) := ae_restrict_mem measurableSet_Ioo
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := S) hw, ae_restrict_mem (μ := freeRanks D.s) hs] with w hw hW
    exact h (.branch a w) ⟨hA, hw, hW⟩
  dsimp only [μ] at hFresh hSep hSame hBranch
  unfold withinMoveIntegral rankedSourceEvaluation
  dsimp only
  simp only [hOld, hFresh, hSep, hSame, hBranch]

private theorem withinMoveIntegral_abs_le_legalV6 {D : Trial} {k : ℕ} {H : HistoryTree k} (hk : 0 < k)
    (F : WithinMove H.vertices k → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ u, legalMove D H.skeleton u → |F u| ≤ B) :
    |withinMoveIntegral (D := D) H F| ≤ (4 * (k : ℝ)^2 + 2 * k + 1) * B := by
  let G := fun u => if legalMove D H.skeleton u then F u else 0
  have hG (u : WithinMove H.vertices k) : |G u| ≤ B := by
    by_cases hu : legalMove D H.skeleton u
    · simpa only [G, ite_eq_left hu] using hF u hu
    · simpa only [G, ite_eq_right hu, abs_zero] using hB
  rw [withinMoveIntegral_congr_legalV6 hk F G (fun u hu => by simp only [G, ite_eq_left hu])]
  exact Marked.withinMoveIntegral_abs_le H hk G B hB hG

theorem connectedAppends_abs_le_legalV6 {D : Trial} (A : ConnectedAppends D 4)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ (u : A.FirstChoice), legalMove D A.base.skeleton u → ∀ (v : A.SecondChoice u),
      legalMove D (u.apply A.first).after.skeleton v → |F u v| ≤ B) :
    |A.integral F| ≤ (73 * 157) * B := by
  unfold ConnectedAppends.integral
  have h73 : (4 * (4 : ℝ)^2 + 2 * 4 + 1) = 73 := by norm_num
  rw [mul_assoc, ← h73]
  apply withinMoveIntegral_abs_le_legalV6 (by decide) _ (mul_nonneg (by norm_num) hB)
  intro u hu
  let U := u.apply A.first
  have hp : 0 < U.arity := Nat.zero_lt_of_lt U.first.isLt
  have hUp : (U.arity : ℝ) ≤ 6 := by exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
  apply (withinMoveIntegral_abs_le_legalV6 hp (F u) hB (hF u hu)).trans
  apply mul_le_mul_of_nonneg_right _ hB
  have huSq := pow_le_pow_left₀ (Nat.cast_nonneg U.arity) hUp 2
  linarith only [hUp, huSq]

end SKUpper
