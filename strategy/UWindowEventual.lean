module
public import UWindowTrial

@[expose] public section

open Set SKUpper Filter

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

set_option maxHeartbeats 1400000 in
theorem trial_window_scales {C Q top : ℝ} (hC : 1 ≤ C) (hQ : 1 ≤ Q)
    (hTop : top ∈ Ioo (0:ℝ) 1) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A v : ℝ, 1 ≤ A → A ≤ (ell n)^B →
      A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      let r := radius n
      let t := root n
      let W := width r A
      r ≤ W ∧ W ≤ 1 ∧ rankWidth r A ≤ v ∧ A ≤ r^(-(7/20:ℝ)) ∧
      Q*t^40 ≤ top/8 ∧ Real.sqrt r ≤ 1-top ∧
        ∀ k : ℝ, 1 ≤ k → k ≤ (t⁻¹)^16 →
          W ≤ cutoff C A v k ∧ Q*t^40 ≤ cutoff C A v k := by
  have hC₀ := zero_lt_one.trans_le hC
  have h100C : 1 ≤ 100*C := by linarith only [hC]
  filter_upwards [eventually_gt_atTop (0:ℕ),polylog_to_root (by norm_num : (1:ℝ) ≤ 1) B,
    polylog_to_root h100C (B*3),polylog_to_root hQ 0,
    root_small_multiple (A:=8*Q/top) (p:=40) (by decide),
    root_small_multiple (A:=1/(1-top)) (p:=50) (by decide)]
      with n hn hB hCB hQn hΔ hHead A v hA hAb hv hv₁
  let r := radius n
  let t := root n
  let W := width r A
  have hr := radius_pos hn
  have ht := root_pos hn
  have ht₁ := root_le hn
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hInvv : v⁻¹ ≤ A^2 := by
    refine (inv_anti₀ (Real.rpow_pos_of_pos hA₀ _) hv).trans ?_
    rw [← Real.rpow_neg hA₀.le,neg_neg,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hBA : 100*C*A^3 ≤ t⁻¹ := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hA₀.le hAb _) (by positivity)).trans ?_
    rwa [← pow_mul]
  have hAinv : A ≤ t⁻¹ := hAb.trans (by simpa only [one_mul] using hB)
  have hVin : v⁻¹ ≤ t⁻¹ :=
    hInvv.trans ((pow_le_pow_right₀ hA (by decide : (2:ℕ) ≤ 3)).trans
      ((le_mul_of_one_le_left (pow_nonneg hA₀.le _) h100C).trans hBA))
  have hvT : t ≤ v := (inv_le_inv₀ hv₀ ht).mp hVin
  have hWlo : r ≤ W := le_mul_of_one_le_right hr.le (Real.one_le_rpow hA (by norm_num))
  have hWhi : W ≤ t^99 := by
    calc
      _ ≤ r*A := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hA (show (89/100:ℝ) ≤ 1 by norm_num)).trans_eq
          (Real.rpow_one A)) hr.le
      _ ≤ r*t⁻¹ := mul_le_mul_of_nonneg_left hAinv hr.le
      _ = _ := by
        rw [show r = (root n)^100 from (root_pow n).symm]
        change t^100*t⁻¹ = t^99
        rw [show (100:ℕ)=99+1 by decide,pow_add,pow_one,mul_assoc,mul_inv_cancel₀ ht.ne',mul_one]
  have hΔhi : Q*t^40 ≤ t^39 := by
    have hQ' : Q ≤ t⁻¹ := by simpa only [pow_zero,mul_one] using hQn
    exact (mul_le_mul_of_nonneg_right hQ' (pow_nonneg ht.le 40)).trans_eq (by
      rw [show (40:ℕ)=1+39 by decide,pow_add,pow_one,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul])
  have hRankW : rankWidth r A ≤ v := by
    have h : rankWidth r A ≤ W :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le
    have hpow : t^99 ≤ t := by
      simpa only [pow_one] using (pow_le_pow_of_le_one ht.le ht₁ (by decide : (1:ℕ) ≤ 99))
    exact h.trans (hWhi.trans (hpow.trans hvT))
  have hEarly : A ≤ r^(-(7/20:ℝ)) := by
    refine hAinv.trans ?_
    unfold t root r
    rw [← Real.rpow_neg hr.le]
    exact Real.rpow_le_rpow_of_exponent_ge hr (radius_le hn) (by norm_num)
  have hTop' : Q*t^40 ≤ top/8 := by
    have h := mul_le_mul_of_nonneg_right hΔ hTop.1.le
    change (8*Q/top*t^40)*top ≤ 1*top at h
    have he : (8*Q/top*t^40)*top = 8*(Q*t^40) := by field_simp [hTop.1.ne']
    rw [he] at h
    linarith only [h]
  have hh : Real.sqrt r ≤ 1-top := by
    rw [show Real.sqrt r = t^50 from (root_sqrt n).symm]
    exact (div_le_one (sub_pos.mpr hTop.2)).mp (by
      rw [div_eq_mul_inv]
      simpa only [one_div,mul_comm] using hHead)
  refine ⟨hWlo,hWhi.trans (pow_le_one₀ ht.le ht₁),hRankW,hEarly,hTop',hh,?_⟩
  intro k hk hk'
  have hη := cutoff_pos hC₀ hA₀ hv₀ (zero_lt_one.trans_le hk)
  have hU : A^(13/25:ℝ) ≤ A :=
    (Real.rpow_le_rpow_of_exponent_le hA (show (13/25:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have he : (cutoff C A v k)⁻¹ ≤ (t^33)⁻¹ := by
    unfold cutoff
    rw [inv_div]
    calc
      _ = (100*C*(A^(13/25:ℝ)*v⁻¹))*k^2 := by ring
      _ ≤ (100*C*A^3)*k^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul hU hInvv (inv_nonneg.mpr hv₀.le) hA₀.le).trans_eq (by ring)
      _ ≤ t⁻¹*((t⁻¹)^16)^2 := mul_le_mul hBA
        (pow_le_pow_left₀ (zero_le_one.trans hk) hk' 2) (sq_nonneg _) (inv_nonneg.mpr ht.le)
      _ = _ := by rw [← pow_mul,← pow_succ',← inv_pow]
  have hEt : t^33 ≤ cutoff C A v k := (inv_le_inv₀ hη (pow_pos ht _)).mp he
  exact ⟨hWhi.trans ((pow_le_pow_of_le_one ht.le ht₁ (by decide : (33:ℕ) ≤ 99)).trans hEt),
    hΔhi.trans ((pow_le_pow_of_le_one ht.le ht₁ (by decide : (33:ℕ) ≤ 39)).trans hEt)⟩

end
end SKSharp.UpperFlank
