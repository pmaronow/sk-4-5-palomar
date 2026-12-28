module
public import ULongWindowPrices
public import UWindowEventual
public import UWideTailScale

@[expose] public section

open Set SKUpper Filter

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

private theorem root_power_eq {n p : ℕ} (hn : 0 < n) :
    root n^p = (radius n)^((p:ℝ)/100) := by
  unfold root
  rw [← Real.rpow_natCast _ p,← Real.rpow_mul (radius_pos hn).le]
  congr 1
  ring

set_option maxHeartbeats 1550000 in
theorem long_trial_window_scales {C Q top : ℝ} (hC : 1 ≤ C) (hQ : 1 ≤ Q)
    (hTop : top ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, ∀ A v : ℝ, 1 ≤ A → A ≤ (radius n)^(-(7/20:ℝ)) →
      A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      let r := radius n
      let t := root n
      let W := width r A
      r ≤ W ∧ W ≤ 1 ∧ rankWidth r A ≤ v ∧
      Q*t^40 ≤ top/8 ∧ Real.sqrt r ≤ 1-top ∧
        ∀ k : ℝ, 1 ≤ k → k ≤ t⁻¹ →
          W ≤ longWindowCutoff C A v k ∧ Q*t^40 ≤ longWindowCutoff C A v k := by
  have h100C : 1 ≤ 100*C := by linarith only [hC]
  filter_upwards [eventually_gt_atTop (0:ℕ),polylog_to_root h100C 0,polylog_to_root hQ 0,
    root_small_multiple (A:=8*Q/top) (p:=40) (by decide),
    root_small_multiple (A:=1/(1-top)) (p:=50) (by decide)] with n hn hC₀ hQ₀ hTopΔ hTopHead
  intro A v hA hSpan hv hv₁ r t W
  have hr : 0 < r := radius_pos hn
  have hr₁ : r ≤ 1 := radius_le hn
  have ht : 0 < t := root_pos hn
  have ht₁ : t ≤ 1 := root_le hn
  have hAp : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨hRank,hHW⟩ := cappedBand_scales hr hr₁ hA hSpan hv
  have hvT : t^36 ≤ v := by
    rw [root_power_eq hn (p := 36),show ((36:ℕ):ℝ)/100=9/25 by norm_num]
    exact hRank
  have hCutT : t^36 ≤ A^(-(13/25:ℝ)) := by
    rw [root_power_eq hn (p := 36),show ((36:ℕ):ℝ)/100=9/25 by norm_num]
    have h := Real.rpow_le_rpow_of_nonpos hAp hSpan (by norm_num : -(13/25:ℝ)≤0)
    rw [← Real.rpow_mul hr.le,show -(7/20:ℝ)* -(13/25)=91/500 by norm_num] at h
    exact (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num)).trans h
  have hWlo : r ≤ W := le_mul_of_one_le_right hr.le (Real.one_le_rpow hA (by norm_num))
  have hW₆₈ : W ≤ t^68 := by
    calc
      _ ≤ r*(r^(-(7/20:ℝ)))^(89/100:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hAp.le hSpan (by norm_num)) hr.le
      _ = r^(1377/2000:ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one r]
        rw [← Real.rpow_mul hr.le,← Real.rpow_add hr]
        norm_num
      _ ≤ _ := by
        rw [root_power_eq hn (p := 68)]
        exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num)
  have hQt : Q*t^40 ≤ t^39 := by
    have hQ' : Q ≤ t⁻¹ := by simpa only [pow_zero,mul_one] using hQ₀
    exact (mul_le_mul_of_nonneg_right hQ' (pow_nonneg ht.le 40)).trans_eq (by
      rw [show (40:ℕ)=1+39 by decide,pow_add,pow_one,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul])
  have hTopΔ' : Q*t^40 ≤ top/8 := by
    have h := mul_le_mul_of_nonneg_right hTopΔ hTop.1.le
    change (8*Q/top*t^40)*top ≤ 1*top at h
    have he : (8*Q/top*t^40)*top = 8*(Q*t^40) := by field_simp [hTop.1.ne']
    rw [he] at h
    linarith only [h]
  have hHead : Real.sqrt r ≤ 1-top := by
    rw [show Real.sqrt r = t^50 from (root_sqrt n).symm]
    exact (div_le_one (sub_pos.mpr hTop.2)).mp (by
      rw [div_eq_mul_inv]
      simpa only [one_div,mul_comm] using hTopHead)
  refine ⟨hWlo,hW₆₈.trans (pow_le_one₀ ht.le ht₁),hHW,hTopΔ',hHead,?_⟩
  intro k hk hk'
  have hk₀ := zero_lt_one.trans_le hk
  have hDen : 0 < 100*C*k^2 := by positivity [zero_lt_one.trans_le hC]
  have hC' : 100*C ≤ t⁻¹ := by simpa only [pow_zero,mul_one] using hC₀
  have hDen' : 100*C*k^2 ≤ (t⁻¹)^3 := by
    have hK := pow_le_pow_left₀ hk₀.le hk' 2
    exact (mul_le_mul hC' hK (sq_nonneg _) (inv_nonneg.mpr ht.le)).trans_eq (by ring)
  have hTime : t^39*(t⁻¹)^3 = t^36 := by
    rw [inv_pow,show (39:ℕ)=36+3 by decide,pow_add,mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),mul_one]
  have hLow : t^39 ≤ longWindowCutoff C A v k := by
    unfold longWindowCutoff
    rw [le_div_iff₀ hDen]
    exact ((mul_le_mul_of_nonneg_left hDen' (pow_nonneg ht.le 39)).trans_eq hTime).trans (le_min hvT hCutT)
  exact ⟨hW₆₈.trans ((pow_le_pow_of_le_one ht.le ht₁ (by decide : (39:ℕ)≤68)).trans hLow),hQt.trans hLow⟩

end
end SKSharp.UpperFlank
