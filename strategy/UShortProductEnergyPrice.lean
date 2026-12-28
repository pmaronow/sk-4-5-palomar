module
public import UShortProductVariance
public import UShortPhysicalMixedPrice
public import MovingProduct

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper SKUpper

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem raw_mixed_integrable {T : Type*} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) [IsFiniteMeasure χ] {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) {W : ℝ} (hW : 0 < W) (n : ℕ) :
    Integrable (fun z : T×Sample D => rawInnovation D (q z.1) z.2*(rawPlanted D (t z.1) z.2/W)^n)
      (χ.prod (physicalLaw D)) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  apply Integrable.of_bound (C:=4*(4/W)^n) (raw_mixed_integrand D hq ht W n).aestronglyMeasurable
  refine .of_forall fun z => ?_
  rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos hW]
  exact mul_le_mul (rawInnovation_bound D _ _) (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (rawPlanted_bound D _ _) hW.le) _) (by positivity) (by norm_num)

theorem weighted_mixed_raw_prod {T : Type*} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) [IsFiniteMeasure χ] {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) {W : ℝ} (hW : 0 < W) (n : ℕ) :
    (∫ z : T×Sample D,rawInnovation D (q z.1) z.2*(rawPlanted D (t z.1) z.2/W)^n
      ∂χ.prod (physicalLaw D)) = weightedMixedMoment D χ q t W n :=
  (integral_prod_symm _ (raw_mixed_integrable D χ hq ht hW n)).trans (weightedMixedMoment_raw D χ hq ht W n).symm

private theorem normalized_slot_bound {J : Type*} [Fintype J] [DecidableEq J]
    {u z : J → ℝ} (hU : ∀ k, |u k| ≤ 1+|z k|) (j : J) :
    (∏ k ∈ Finset.univ.erase j,u k)^2 ≤
      (2:ℝ)^(2*Fintype.card J)*(1+∑ k, (z k)^(2*Fintype.card J)) := by
  let s := (Finset.univ : Finset J).erase j
  have hS : 2*1*s.card ≤ 2*Fintype.card J := by
    simp only [mul_one]
    have h := Finset.card_le_card (Finset.erase_subset j (Finset.univ : Finset J))
    exact Nat.mul_le_mul_left _ (by simpa only [Finset.card_univ] using h)
  have hh := SKSharp.Moving.prod_moment_sq (s:=s) (d:=1) z hS
  simp only [pow_one] at hh
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans (hh.trans ?_)
  · rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => hU k)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    simp_rw [pow_mul,sq_abs,← pow_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun k _ _ => by
      rw [pow_mul]; positivity)

def normalizedProductBudget {T J : Type*} [MeasurableSpace T] [Fintype J] (D : Trial)
    (χ : Measure T) (q : J → T → Level) (W : ℝ) :=
  ∑ j,(weightedMixedMoment D χ (q j) (q j) W 0+
    ∑ k,weightedMixedMoment D χ (q j) (q k) W (2*Fintype.card J))

set_option maxHeartbeats 2000000 in
theorem normalized_product_energy_price {T J : Type*} [MeasurableSpace T] [Fintype J] [DecidableEq J]
    (D : Trial) (χ : Measure T) [IsFiniteMeasure χ] (q : J → T → Level)
    (hq : ∀ j, Measurable (q j)) {W H : ℝ} (hW : 0 < W)
    {φ : J → ℝ → ℝ} (hφ : ∀ j, Measurable (φ j))
    (hφB : ∀ j x, |x| ≤ 4 → |φ j x| ≤ 1+|x/W|)
    {b : J → ℝ} (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1/H) :
    (∫ sample,∫ z,markedProductEnergy D q φ b (rawPlanted D) (rawInnovation D) (z,sample) ∂χ
      ∂physicalLaw D) ≤
        (H⁻¹)^2*(2:ℝ)^(2*Fintype.card J)*normalizedProductBudget D χ q W := by
  let P : Measure (Sample D) := physicalLaw D
  let _ : IsProbabilityMeasure P :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let n := 2*Fintype.card J
  let C := (H⁻¹)^2*(2:ℝ)^n
  let x (j : J) (p : T×Sample D) := rawPlanted D (q j p.1) p.2/W
  let e (j : J) (p : T×Sample D) := rawInnovation D (q j p.1) p.2
  let V := markedProductEnergy D q φ b (rawPlanted D) (rawInnovation D)
  let V' (p : T×Sample D) := ∑ j,(e j p+∑ k,e j p*(x k p)^n)
  have hNn (j : J) (p : T×Sample D) : 0 ≤ e j p := Path.innovation_nonneg D (q j p.1) p.2
  have hB (j : J) (z : ℝ) (hz : |z| ≤ 4) : |φ j z| ≤ 1+4/W := by
    have h := hφB j z hz
    rw [abs_div,abs_of_pos hW] at h
    exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hz hW.le))
  have hVi : Integrable V (χ.prod P) :=
    Integrable.of_bound (markedProductEnergy_joint D hq hφ b (rawPlanted_joint D) (rawInnovation_joint D)).aestronglyMeasurable
      (markedEnergyBound b (fun _ => 1+4/W)) (.of_forall fun p =>
        markedProductEnergy_bound D q hB b (rawPlanted_bound D) (rawInnovation_bound D) p)
  have hVi₀ (j : J) : Integrable (e j) (χ.prod P) := by
    simpa only [x,e,pow_zero,mul_one] using raw_mixed_integrable D χ (hq j) (hq j) hW 0
  have hVi₁ (j k : J) : Integrable (fun p => e j p*(x k p)^n) (χ.prod P) :=
    raw_mixed_integrable D χ (hq j) (hq k) hW n
  have hI (j : J) : Integrable (fun p => e j p+∑ k,e j p*(x k p)^n) (χ.prod P) :=
    (hVi₀ j).add (integrable_finsetSum _ fun k _ => hVi₁ j k)
  have hBV (p : T×Sample D) : V p ≤ C*V' p := by
    unfold V V' markedProductEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hS := normalized_slot_bound
      (u:=fun k => φ k (rawPlanted D (q k p.1) p.2)) (z:=fun k => x k p)
      (fun k => hφB k _ (rawPlanted_bound D _ _)) j
    have hB' := pow_le_pow_left₀ (hb j).1 (hb j).2 2
    rw [one_div] at hB'
    have hPos : 0 ≤ (2:ℝ)^n*(1+∑ k,x k p^n) := by
      unfold n
      apply mul_nonneg (by positivity)
      apply add_nonneg zero_le_one
      exact Finset.sum_nonneg fun k _ => by rw [pow_mul]; positivity
    rw [mul_pow]
    calc
      _ ≤ ((H⁻¹)^2*((2:ℝ)^n*(1+∑ k,x k p^n)))*e j p :=
        mul_le_mul_of_nonneg_right (mul_le_mul hB' hS (sq_nonneg _) (sq_nonneg _)) (hNn j p)
      _ = _ := by unfold C; rw [← Finset.mul_sum]; ring
  have hVI : Integrable V' (χ.prod P) := integrable_finsetSum _ fun j _ => hI j
  have h := integral_mono hVi (hVI.const_mul C) hBV
  rw [integral_const_mul] at h
  have hL : (∫ p,V p ∂χ.prod P) = ∫ sample,∫ z,V (z,sample) ∂χ ∂P := integral_prod_symm _ hVi
  have hRR : (∫ p,V' p ∂χ.prod P) = normalizedProductBudget D χ q W := by
    unfold V' normalizedProductBudget
    rw [integral_finsetSum _ (fun j _ => hI j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_add (hVi₀ j) (integrable_finsetSum _ (fun k _ => hVi₁ j k)),
      integral_finsetSum _ (fun k _ => hVi₁ j k)]
    congr 1
    · simpa only [pow_zero,mul_one,e] using weighted_mixed_raw_prod D χ (hq j) (hq j) hW 0
    · exact Finset.sum_congr rfl fun k _ => weighted_mixed_raw_prod D χ (hq j) (hq k) hW n
  rw [hL,hRR] at h
  exact h

end
end SKSharp.UpperFlank
