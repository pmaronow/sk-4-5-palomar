module
public import SKUpper.Route.Marked.ThirdNativeOverlayIntegrals
import all SKUpper.Route.Marked.ThirdNativeRankPrice
import all SKUpper.Route.Marked.ThirdNativeMixedRankPrice
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper.Route.MarkedHeat.ThirdNative

open private cube_nonneg cube_continuous from SKUpper.Route.Marked.ThirdNativeRankPrice
open private budgetCube_nonneg budgetCube_le from SKUpper.Route.Marked.ThirdNativeMixedRankPrice

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

private def rosterCount {n : ℕ} (o : Fin 3 → Fin 2 ⊕ Fin n) (k : Fin 2 ⊕ Fin n) : ℕ :=
  (Finset.univ.filter fun t => o t = k).card

private theorem rosterCount_fresh_le_two {n : ℕ} (o : Fin 3 → Fin 2 ⊕ Fin n)
    (ho : ¬ SingleFreshRoster o) (i : Fin n) : rosterCount o (.inr i) ≤ 2 := by
  let S := (Finset.univ : Finset (Fin 3)).filter fun t => o t = .inr i
  change S.card ≤ 2
  by_contra! hn
  have hl : (Finset.univ : Finset (Fin 3)).card ≤ S.card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Nat.succ_le_of_lt hn
  have he : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hl
  apply ho
  refine ⟨i, fun a => ?_⟩
  have ma : a ∈ S := by rw [he]; exact Finset.mem_univ _
  exact (Finset.mem_filter.mp ma).2

private theorem group_roster_prod {n : ℕ} (o : Fin 3 → Fin 2 ⊕ Fin n)
    (f : Fin 2 ⊕ Fin n → ℝ) :
    (∏ a, f (o a)) =
      (∏ i : Fin 2, f (.inl i) ^ rosterCount o (.inl i)) *
      (∏ j : Fin n, f (.inr j) ^ rosterCount o (.inr j)) := by
  rw [← Finset.prod_fiberwise' Finset.univ o f]
  simp only [Finset.prod_const, rosterCount, Fintype.prod_sum_type]

theorem UniformBudgetOn.scale_nonneg {D : Trial} {Δ v A : ℝ}
    (budget : UniformBudgetOn D Δ v A) (hA : 0 ≤ A) :
    0 ≤ taylorThirdIndependentScaleV2 D Δ v A := by
  have hΔ : 0 ≤ Δ := (inv_nonneg.mpr (Nat.cast_nonneg _)).trans budget.width_lower
  have hL : 0 ≤ logSize D.N := zero_le_one.trans (logSize_ge_one _)
  have hM : 0 ≤ clockMass D.N D.β D.ρ :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) budget.time_pos.le)
  unfold taylorThirdIndependentScaleV2
  exact div_nonneg (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hL _))
    (add_nonneg zero_le_one (div_nonneg hΔ budget.band_pos.le))) hM

private theorem activeRoot_power_price {D : Trial} {Δ v A : ℝ}
    (budget : UniformBudgetOn D Δ v A) (hA : 0 ≤ A) (k : ℕ) (hk : k ≤ 2) :
    let P := taylorThirdIndependentScaleV2 D Δ v A
    Integrable (fun w => activeCubeRoot D w ^ k) (overlayRanks D) ∧
      (∫ w, activeCubeRoot D w ^ k ∂overlayRanks D) ≤
        2 * (P ^ (1/3 : ℝ)) ^ k := by
  intro P
  have hP : 0 ≤ P := budget.scale_nonneg hA
  have hFi (d : ℝ) (hd : 0 ≤ d) : Integrable (fun z => cube D z ^ d) (freeMeasure D) := by
    let : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
    exact ((cube_continuous D budget.time_pos).rpow_const (fun _ => Or.inr hd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  interval_cases k
  · simp only [pow_zero, mul_one, integral_const, smul_eq_mul, mul_one]
    exact ⟨integrable_const _, overlay_real_mass_le_two D⟩
  · simp only [pow_one]
    obtain ⟨hi, he⟩ := activeRead_integrable_integral D (hFi (1/3) (by norm_num))
    refine ⟨hi, ?_⟩
    change (∫ w, activeRead D (fun z => cube D z ^ (1/3:ℝ)) w ∂overlayRanks D) ≤ _
    rw [he]
    exact budget.firstFraction.trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hP _) (by norm_num))
  · have heF : (fun w => activeCubeRoot D w ^ 2) =
        activeRead D (fun z => cube D z ^ (2/3 : ℝ)) := by
      funext w
      by_cases hw : w ∈ activeRanks D
      · simp only [activeCubeRoot, activeRead, indicator_of_mem hw]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (cube_nonneg D _)]
        norm_num
      · simp [activeCubeRoot, activeRead, hw]
    rw [heF]
    obtain ⟨hi, he⟩ := activeRead_integrable_integral D (hFi (2/3) (by norm_num))
    refine ⟨hi, ?_⟩
    rw [he, ← Real.rpow_natCast, ← Real.rpow_mul hP]
    have hn : (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 3 := by norm_num
    rw [hn]
    exact budget.secondFraction.trans (le_mul_of_one_le_left (Real.rpow_nonneg hP _) (by norm_num))

theorem UniformBudgetOn.regularTerm_integral_le {D : Trial} {Δ v A : ℝ}
    (budget : UniformBudgetOn D Δ v A) (hA : 0 ≤ A) (p q : Level) {n : ℕ}
    (o : Fin 3 → Fin 2 ⊕ Fin n) :
    let P := taylorThirdIndependentScaleV2 D Δ v A
    Integrable (fun r => terminalRegularTerm D p q r o) (overlayRankLaw D n) ∧
      (∫ r, terminalRegularTerm D p q r o ∂overlayRankLaw D n) ≤
        (2 : ℝ)^n * (cube D p + cube D q + P) := by
  intro P
  have hP : 0 ≤ P := budget.scale_nonneg hA
  by_cases ho : SingleFreshRoster o
  · simp only [terminalRegularTerm, ite_eq_left ho, integral_zero]
    exact ⟨integrable_const (0 : ℝ), mul_nonneg (by positivity)
      (add_nonneg (add_nonneg (cube_nonneg D p) (cube_nonneg D q)) hP)⟩
  let C (i : Fin 2) := ![cube D p ^ (1/3 : ℝ),cube D q ^ (1/3 : ℝ)] i
  let K := ∏ i : Fin 2, C i ^ rosterCount o (.inl i)
  let X (i : Fin n) (w : ℝ) := activeCubeRoot D w ^ rosterCount o (.inr i)
  have hK : 0 ≤ K := Finset.prod_nonneg fun i _ => by
    apply pow_nonneg
    fin_cases i
    · exact Real.rpow_nonneg (cube_nonneg D p) _
    · exact Real.rpow_nonneg (cube_nonneg D q) _
  have hX (i : Fin n) : Integrable (X i) (overlayRanks D) ∧
      (∫ w, X i w ∂overlayRanks D) ≤
        2 * (P ^ (1/3 : ℝ)) ^ rosterCount o (.inr i) :=
    activeRoot_power_price budget hA _ (rosterCount_fresh_le_two o ho i)
  have hX₀ (i : Fin n) (w : ℝ) : 0 ≤ X i w :=
    pow_nonneg (activeRead_nonneg D (fun z => Real.rpow_nonneg (cube_nonneg D z) _) w) _
  have he : (fun r => terminalRegularTerm D p q r o) =
      fun r => K * ∏ i, X i (r i) := by
    funext r
    rw [terminalRegularTerm, ite_eq_right ho, group_roster_prod]
    rfl
  rw [he]
  have hi := Integrable.fintype_prod (μ := fun _ : Fin n => overlayRanks D) fun i => (hX i).1
  refine ⟨hi.const_mul K, ?_⟩
  let Z (a : Fin 2 ⊕ Fin n) := budgetCube D p q P a
  let Y (a : Fin 2 ⊕ Fin n) := Z a ^ (1/3 : ℝ)
  have hz (a : Fin 2 ⊕ Fin n) : 0 ≤ Z a := budgetCube_nonneg D p q hP a
  have hOld (i : Fin 2) : Y (.inl i) = C i := by fin_cases i <;> rfl
  have hYoung : (∏ a, Y (o a)) ≤ cube D p + cube D q + P := by
    have h := Real.geom_mean_le_arith_mean3_weighted
      (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3) (by norm_num) (by norm_num) (by norm_num)
      (hz (o 0)) (hz (o 1)) (hz (o 2)) (by norm_num)
    rw [Fin.prod_univ_three]
    change Y (o 0) * Y (o 1) * Y (o 2) ≤ _
    refine h.trans ?_
    linarith only [budgetCube_le D p q hP (o 0), budgetCube_le D p q hP (o 1),
      budgetCube_le D p q hP (o 2)]
  change (∫ r, K * ∏ i, X i (r i) ∂(Measure.pi (fun _ : Fin n => overlayRanks D))) ≤ _
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  calc
    _ ≤ K * ∏ i, (2 * (P ^ (1/3 : ℝ)) ^ rosterCount o (.inr i)) :=
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun i _ => integral_nonneg (hX₀ i)) (fun i _ => (hX i).2)) hK
    _ = (2 : ℝ)^n * (∏ a, Y (o a)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        group_roster_prod, show (∏ i : Fin 2, Y (.inl i) ^ rosterCount o (.inl i)) = K by
          simp only [K, hOld]]
      have hf (j : Fin n) : Y (.inr j) = P ^ (1/3 : ℝ) := rfl
      simp_rw [hf]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hYoung (by positivity)

end SKUpper.Route.MarkedHeat.ThirdNative
