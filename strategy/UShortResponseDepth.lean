module
public import URankScale
public import URankFullSpan
public import UShortScheduleBudget

@[expose] public section

open Filter

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

def shortResponseDepth (n : ℕ) : ℕ := ⌈(20*ell n)^(1/3:ℝ)⌉₊

theorem shortResponseDepth_size {n : ℕ} (hn : 0 < n) :
    (shortResponseDepth n:ℝ)+1 ≤ 5*(ell n)^(1/3:ℝ) := by
  have hℓ := ell_ge_one hn
  have hℓ₀ := zero_le_one.trans hℓ
  have h1 := Real.one_le_rpow hℓ (by norm_num : (0:ℝ) ≤ 1/3)
  have hx : (20:ℝ)^(1/3:ℝ) ≤ 3 := by
    have h : (20:ℝ) ≤ 3^3 := by norm_num
    refine (Real.rpow_le_rpow (by norm_num) h (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
    rw [← Real.rpow_natCast (3:ℝ) 3,← Real.rpow_mul (by norm_num : 0 ≤ (3:ℝ))]
    norm_num
  have hC := Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity : 0 ≤ 20*ell n) (1/3:ℝ))
  have hS : (20*ell n)^(1/3:ℝ) ≤ 3*(ell n)^(1/3:ℝ) := by
    rw [Real.mul_rpow (by norm_num) hℓ₀]
    exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hℓ₀ _)
  unfold shortResponseDepth
  linarith only [hC,hS,h1]

theorem shortResponseDepth_tail {n : ℕ} (hn : 0 < n) :
    1/(2:ℝ)^(shortResponseDepth n)^3 ≤ radius n ^ 9 := by
  have hr := radius_pos hn
  have hℓ := ell_ge_one hn
  have hPow : 20*ell n ≤ ((shortResponseDepth n:ℕ):ℝ)^3 := by
    have he : ((20*ell n)^(1/3:ℝ))^3 = 20*ell n := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ 20*ell n)]
      norm_num
    rw [← he]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (Nat.le_ceil _) _
  have hl : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  have he : Real.log (radius n) = 1-ell n := by unfold ell; ring
  apply (Real.log_le_log_iff (by positivity) (pow_pos hr _)).mp
  rw [Real.log_div (by norm_num) (by positivity),Real.log_one,zero_sub,Real.log_pow,Real.log_pow,he]
  push_cast
  have hb := mul_le_mul
    (show 20*ell n ≤ (shortResponseDepth n:ℝ)^3 from hPow) hl (by positivity) (by positivity : 0 ≤ (shortResponseDepth n:ℝ)^3)
  nlinarith only [hb,hℓ]

theorem shortResponseDepth_geometry (B : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ J*ell n →
      ∀ A v : ℝ, 1 ≤ A → A ≤ (ell n)^B → A^(-(501/500:ℝ)) ≤ v →
      let d := shortResponseDepth n
      (1/(2:ℝ)^(d^3) ≤ radius n ^ 9) ∧
      (∀ i ≤ d, upperTotalSpan (radius n) A j i ≤ (radius n)^(199/200:ℝ)) ∧
      2*upperRankShift (radius n) A d ≤ v/upperGrowth A j := by
  filter_upwards [eventually_gt_atTop (0:ℕ),upper_schedule_small (D:=5) hJ B,
    upper_total_span_small_eventually B] with n hn hSchedule hSpan j hj A v hA hAb hv
  obtain ⟨hS,hEnd⟩ := hSchedule (shortResponseDepth n) j (shortResponseDepth_size hn) hj A v hA hAb hv
  exact ⟨shortResponseDepth_tail hn,fun i hi => hSpan A hA hAb j i (hS i hi),hEnd⟩

end
end SKSharp.UpperFlank
