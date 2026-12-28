module
public import SKUpper.Assemblies.III.CrossedReuseChart
public import SKUpper.Assemblies.III.OriginalThermalRankSumsV6
import all SKUpper.Assemblies.III.CrossedReuseChart

@[expose] public section
noncomputable section

open MeasureTheory Set QuantitativeFollowup
open scoped Classical

namespace SKUpper.MatchedReuseV6

private theorem addressRanks_ae {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k)
    {S : Set ℝ} (hS : MeasurableSet S) (h : ∀ᵐ r ∂freeRanks D.s, r ∈ S) :
    ∀ᵐ a ∂addressRankMeasure D T, ∀ r ∈ choiceRanks a, r ∈ S := by
  have hSet : MeasurableSet {a : AddressChoice v | ∀ r ∈ choiceRanks a, r ∈ S} := by
    refine measurableSet_sum_iff.2 ⟨?_, ?_⟩
    · simp [choiceRanks]
    · change MeasurableSet {p : Fin (v+1) × ℝ | ∀ r ∈ choiceRanks (Sum.inr p), r ∈ S}
      have hEq : {p : Fin (v+1) × ℝ | ∀ r ∈ choiceRanks (Sum.inr p), r ∈ S} = Prod.snd ⁻¹' S := by
        ext p
        simp [choiceRanks]
      rw [hEq]
      exact measurable_snd hS
  rw [addressRankMeasure, ae_finsetSum_measure_iff]
  intro i _
  rw [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff hSet).2 (by simp [choiceRanks])
  · have hm : Measurable (fun r : ℝ => (Sum.inr (i,r) : AddressChoice v)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    apply (ae_map_iff hm.aemeasurable hSet).2
    exact (ae_restrict_of_ae h).mono (fun r hr => by simpa [choiceRanks] using hr)

private theorem withinMoveIntegral_rankCongr {D : Trial} {k : ℕ} {H : HistoryTree k} (hk : 0 < k)
    {S : Set ℝ} (hS : MeasurableSet S) (hae : ∀ᵐ r ∂freeRanks D.s, r ∈ S)
    (F G : WithinMove H.vertices k → ℝ)
    (h : ∀ u, legalMove D H.skeleton u → (∀ r ∈ u.creationRanks, r ∈ S) → F u = G u) :
    withinMoveIntegral (D := D) H F = withinMoveIntegral (D := D) H G := by
  let μ := addressRankMeasure D H.skeleton
  have ha := (addressRankMeasureLaw D H.vertices k H.skeleton hk).2.1
  have hs := addressRanks_ae H.skeleton hS hae
  have hOld (i j : Fin k) : (if hne : i ≠ j then F (.oldPair i j hne) else 0) =
      (if hne : i ≠ j then G (.oldPair i j hne) else 0) := by
    by_cases hne : i ≠ j
    · simpa only [dite_eq_left hne] using h (.oldPair i j hne) trivial (by simp [WithinMove.creationRanks])
    · simp only [dite_eq_right hne]
  have hFresh (i : Fin k) : (∫ a, F (.oldFresh i a) ∂μ) = ∫ a, G (.oldFresh i a) ∂μ :=
    integral_congr_ae ((ha.and hs).mono fun a hA => h (.oldFresh i a) hA.1 hA.2)
  have hSep : (∫ a, ∫ b, F (.separate a b) ∂μ ∂μ) = ∫ a, ∫ b, G (.separate a b) ∂μ ∂μ := by
    apply integral_congr_ae
    exact (ha.and hs).mono fun a hA => integral_congr_ae ((ha.and hs).mono fun b hB =>
      h (.separate a b) ⟨hA.1, hB.1⟩ fun r hr =>
        (List.mem_append.1 hr).elim (hA.2 r) (hB.2 r))
  have hSame : (∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (.same a) ∂μ) =
      ∫ a, cdf D (choiceAddress D H.skeleton a).2 * G (.same a) ∂μ :=
    integral_congr_ae ((ha.and hs).mono fun a hA => congrArg (cdf D (choiceAddress D H.skeleton a).2 * ·)
      (h (.same a) hA.1 hA.2))
  have hBranch : (∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
      F (.branch a w) ∂freeRanks D.s) ∂μ) =
      ∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
        G (.branch a w) ∂freeRanks D.s) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ha, hs] with a hA hGood
    let Z := {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
    have hZ : MeasurableSet Z :=
      parisiFreeQuantile_measurable D.profile.val D.s (measurableSet_Ioi : MeasurableSet (Ioi _))
    have hw : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1 - D.s) := ae_restrict_mem measurableSet_Ioo
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := Z) hw, ae_restrict_mem (μ := freeRanks D.s) hZ,
      ae_restrict_of_ae (s := Z) hae] with w hw hW hGoodw
    refine h (.branch a w) ⟨hA, hw, hW⟩ (fun r hr => ?_)
    rcases List.mem_append.1 hr with hr | hr
    · exact hGood r hr
    · simpa only [List.mem_singleton.1 hr] using hGoodw
  dsimp only [μ] at hFresh hSep hSame hBranch
  unfold withinMoveIntegral rankedSourceEvaluation
  dsimp only
  simp only [hOld, hFresh, hSep, hSame, hBranch]

theorem connectedAppends_rankCongr {D : Trial} (A : ConnectedAppends D 4)
    {S : Set ℝ} (hS : MeasurableSet S) (hae : ∀ᵐ r ∂freeRanks D.s, r ∈ S)
    (F G : (u : A.FirstChoice) → A.SecondChoice u → ℝ)
    (h : ∀ u, legalMove D A.base.skeleton u → (∀ r ∈ u.creationRanks, r ∈ S) →
      ∀ v, legalMove D (u.apply A.first).after.skeleton v → (∀ r ∈ v.creationRanks, r ∈ S) →
      F u v = G u v) : A.integral F = A.integral G := by
  unfold ConnectedAppends.integral
  apply withinMoveIntegral_rankCongr (by decide) hS hae
  intro u hu hru
  exact withinMoveIntegral_rankCongr (Nat.zero_lt_of_lt (u.apply A.first).first.isLt)
    hS hae (F u) (G u) (h u hu hru)

private theorem withinMoveIntegral_abs_le_oneRank {D : Trial} {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) (hk₆ : k ≤ 6) {g : ℝ → ℝ} (hg : Measurable g)
    (hgn : ∀ r, 0 ≤ g r) (hgi : Integrable g (freeRanks D.s)) {B : ℝ} (hB : 0 ≤ B)
    (F : WithinMove H.vertices k → ℝ)
    (h : ∀ u, legalMove D H.skeleton u → |F u| ≤ B + moveRankSum g u) :
    |withinMoveIntegral (D := D) H F| ≤ 160 * (B + 2 * ∫ r, g r ∂freeRanks D.s) := by
  have hz (u : WithinMove H.vertices k) : moveRankSum (fun _ => 0) u = 0 := by
    unfold moveRankSum
    simp
  let _ := Marked.freeRanks_finite D
  have hi : Integrable (fun _ : ℝ => (0 : ℝ)) (freeRanks D.s) := integrable_const 0
  have hb := abs_withinMoveIntegral_rankSums H hk hk₆ (c := fun _ => 0) (g := g)
    measurable_const hg (fun _ => le_rfl) hgn hi hgi (by simpa only [zero_mul] using hi)
    (a := 1) (b := B) (e := 0)
    (by norm_num) hB (by rfl) F (fun u hu => by simpa only [hz, add_zero, one_mul] using h u hu)
  simpa only [integral_zero, zero_mul, mul_zero, add_zero, one_mul] using hb

theorem connectedAppends_abs_le_oneRank {D : Trial} (A : ConnectedAppends D 4)
    {g : ℝ → ℝ} (hg : Measurable g) (hgn : ∀ r, 0 ≤ g r) (hgi : Integrable g (freeRanks D.s))
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ)
    (h : ∀ u v, legalMove D A.base.skeleton u → legalMove D (u.apply A.first).after.skeleton v →
      |F u v| ≤ moveRankSum g u + moveRankSum g v) :
    |A.integral F| ≤ 102400 * ∫ r, g r ∂freeRanks D.s := by
  let G := ∫ r, g r ∂freeRanks D.s
  let L (u : A.FirstChoice) := withinMoveIntegral (D := D) (u.apply A.first).after (F u)
  have hG : 0 ≤ G := integral_nonneg hgn
  have hi (u : A.FirstChoice) (hu : legalMove D A.base.skeleton u) : |L u| ≤
      160 * (moveRankSum g u + 2 * G) := by
    have ha := Marked.addressedAppend_arity_bounds (u.apply A.first)
    exact withinMoveIntegral_abs_le_oneRank _ (by omega) (by omega) hg hgn hgi
      (moveRankSum_nonneg hgn u) _ (fun v hv => h u v hu hv)
  have ho := withinMoveIntegral_abs_le_oneRank A.base (by decide) (by decide) hg hgn hgi
    (B := 2 * G) (by positivity) (fun u => L u / 160) (fun u hu => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 160), div_le_iff₀ (by norm_num : (0 : ℝ) < 160)]
      linarith only [hi u hu])
  have hDiv : withinMoveIntegral (D := D) A.base (fun u => L u / 160) = A.integral F / 160 := by
    simp only [div_eq_mul_inv, withinMoveIntegral_mul, L, ConnectedAppends.integral]
  rw [hDiv, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 160), div_le_iff₀ (by norm_num : (0 : ℝ) < 160)] at ho
  convert ho using 1
  dsimp [G]
  ring

end SKUpper.MatchedReuseV6
