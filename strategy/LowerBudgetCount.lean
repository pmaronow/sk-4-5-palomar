module
public import LowerBudgetScale

@[expose] public section

open Filter
open scoped Topology

namespace SKSharp.BudgetScale
noncomputable section

def order (n : ℕ) : ℕ := ⌈(ell n)^2⌉₊

def cutoff (n : ℕ) : ℕ := ⌈20*ell n⌉₊

theorem order_bounds {n : ℕ} (hn : 0 < n) :
    (ell n)^2 ≤ (order n:ℝ) ∧ (order n:ℝ) ≤ 2*(ell n)^2 := by
  have h := (Nat.ceil_lt_add_one (sq_nonneg (ell n))).le
  have hE : 1 ≤ (ell n)^2 := one_le_pow₀ (ell_ge_one hn)
  exact ⟨Nat.le_ceil _,by unfold order; linarith only [h,hE]⟩

theorem cutoff_bounds {n : ℕ} (hn : 0 < n) :
    20*ell n ≤ (cutoff n:ℝ) ∧ (cutoff n:ℝ) ≤ 21*ell n := by
  have he := ell_ge_one hn
  have h := (Nat.ceil_lt_add_one (show 0 ≤ (20:ℝ)*ell n by positivity)).le
  exact ⟨Nat.le_ceil _,by unfold cutoff; linarith only [h,he]⟩

theorem log_two_ge_half : (1/2:ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by positivity)
  rw [Real.log_inv] at h
  norm_num at h
  linarith only [h]

theorem cutoff_decay {n : ℕ} (hn : 0 < n) :
    ((2:ℝ)^(cutoff n))⁻¹ ≤ (root n)^1000 := by
  have he := ell_ge_one hn
  have hr := root_pos hn
  have hp : (root n)^1000 = (radius n)^10 := by
    rw [show (1000:ℕ)=100*10 by decide,pow_mul,root_pow]
  rw [hp]
  apply (Real.log_le_log_iff (inv_pos.mpr (by positivity)) (pow_pos (radius_pos hn) _)).mp
  rw [Real.log_inv,Real.log_pow,Real.log_pow]
  have h := mul_le_mul (cutoff_bounds hn).1 log_two_ge_half
    (by norm_num) (Nat.cast_nonneg _)
  unfold ell at h
  change -((cutoff n:ℝ)*Real.log 2) ≤ 10*Real.log (radius n)
  linarith only [h]

theorem degree_of_depth {n d : ℕ} (hn : 0 < n)
    (hprev : ∀ i<d, radius n^10 < 1/(2:ℝ)^(i^3)) :
    ((d:ℝ)+1) ≤ 5*(ell n)^(1/3:ℝ) := by
  have hr := radius_pos hn
  have he := ell_ge_one hn
  have hp : 0 < ell n := zero_lt_one.trans_le he
  have hRoot : 1 ≤ (ell n)^(1/3:ℝ) := Real.one_le_rpow he (by norm_num)
  by_cases h : d = 0
  · simp only [h,Nat.cast_zero,zero_add]
    linarith only [hRoot]
  let c : ℕ := d-1
  have hc : c < d := by dsimp [c]; omega
  have hd : d = c+1 := by dsimp [c]; omega
  have h := (Real.log_lt_log_iff (pow_pos hr 10) (by positivity : 0 < 1/(2:ℝ)^(c^3))).mpr (hprev c hc)
  rw [one_div,Real.log_inv,Real.log_pow,Real.log_pow,Nat.cast_pow] at h
  have hc₀ : 0 ≤ (c:ℝ)^3 := by positivity
  have hh := mul_le_mul_of_nonneg_left log_two_ge_half hc₀
  change 10*Real.log (radius n) < -((c:ℝ)^3*Real.log 2) at h
  have hbound : (c:ℝ)^3 ≤ 20*ell n := by unfold ell; linarith only [h,hh]
  have hR : (c:ℝ) ≤ 3*(ell n)^(1/3:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    norm_num
    exact hbound.trans (by linarith only [he])
  rw [hd,Nat.cast_add,Nat.cast_one]
  linarith only [hR,hRoot]

theorem secondary_exponent {J A : ℝ} (hJ : 0 ≤ J) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ((m:ℝ)+1) ≤ J*(ell n)^(1/3:ℝ) →
      (radius n) ^ ((2*(order n:ℝ)+1)/10) ≤
        (radius n) ^ (A*((m:ℝ)+1)) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),ell_tendsto.eventually_ge_atTop (5*max A 0*J)]
    with n hn hE
  intro m hm
  have he := ell_ge_one hn
  have hroot : (ell n)^(1/3:ℝ) ≤ ell n := by
    nth_rw 2 [← Real.rpow_one (ell n)]
    exact Real.rpow_le_rpow_of_exponent_le he (by norm_num)
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hroot hJ)
  have hA : 0 ≤ max A 0 := le_max_right _ _
  apply Real.rpow_le_rpow_of_exponent_ge (radius_pos hn) (radius_le hn)
  have hh : (max A 0)*((m:ℝ)+1) ≤ ((ell n)^2)/5 := calc
    _ ≤ (max A 0)*(J*ell n) := mul_le_mul_of_nonneg_left hm' hA
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hE (zero_le_one.trans he)]
  have hA' := mul_le_mul_of_nonneg_right (le_max_left A 0)
    (add_nonneg (Nat.cast_nonneg m) zero_le_one)
  linarith only [hA',hh,(order_bounds hn).1]

end
end SKSharp.BudgetScale
