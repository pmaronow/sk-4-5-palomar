module
public import UShortDerivativeScale
public import UShortActualDerivative
public import URankScale

@[expose] public section

open Filter

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

theorem inverse_hard_clock_sqrt_le {β r A : ℝ} (hβ : 1 ≤ β) (hr : 0 < r) (hA : 1 ≤ A) :
    Real.sqrt (1/(β^2*A/r^3)) ≤ r^(3/2:ℝ) := by
  refine (Real.sqrt_le_sqrt ((inverse_hard_clock_le hβ hr hA).trans (div_le_self (by positivity) hA))).trans_eq ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hr.le]
  norm_num

theorem short_smooth_clock_scale {β r A R : ℝ} (hβ : 1 ≤ β) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hA : 1 ≤ A) (hR : R ≤ r^(199/200:ℝ)) :
    R*Real.sqrt (1/(β^2*A/r^3)) ≤ r^(23/10:ℝ) := by
  calc
    _ ≤ r^(199/200:ℝ)*r^(3/2:ℝ) :=
      mul_le_mul hR (inverse_hard_clock_sqrt_le hβ hr hA) (Real.sqrt_nonneg _) (Real.rpow_nonneg hr.le _)
    _ = r^(499/200:ℝ) := by rw [← Real.rpow_add hr]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num)

theorem short_seed_smooth_scale {Θ r A : ℝ} (hΘ : 0 ≤ Θ) (hr : 0 < r) (hA : 1 ≤ A)
    (hSmall : r^(3/10:ℝ)*A^2 ≤ 1) :
    Θ*width r A*r^(23/10:ℝ) ≤ Θ*r^3/A := by
  calc
    _ ≤ Θ*(r*A)*r^(23/10:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (width_le_radius_mul hr.le hA) hΘ) (by positivity)
    _ = (Θ*r^3/A)*(r^(3/10:ℝ)*A^2) := by
      have he : r^(23/10:ℝ) = r^2*r^(3/10:ℝ) := by
        rw [← Real.rpow_natCast r 2,← Real.rpow_add hr]
        norm_num
      rw [he]
      have hA' := zero_lt_one.trans_le hA
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hSmall

theorem short_seed_small_eventually (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → A ≤ (ell n)^d →
      (radius n)^(3/10:ℝ)*A^2 ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),polylog_negligible (by norm_num : (1:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) < 3/10) (2*d)] with n hn hPoly A hA hA'
  have hr := radius_pos hn
  have hP : A^2 ≤ (radius n)^(-(3/10:ℝ)) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hA) hA' 2).trans ?_
    rw [← pow_mul, Nat.mul_comm]
    simpa only [one_mul] using hPoly
  exact (mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hr.le _)).trans_eq (by
    rw [← Real.rpow_add hr]; norm_num)

theorem width_power_seed_log {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) :
    width r A/A ≤ rankWidth r A*A^(-(1/10:ℝ)) := by
  have hA' := zero_lt_one.trans_le hA
  unfold width rankWidth
  rw [div_eq_mul_inv,← Real.rpow_neg_one,mul_assoc,← Real.rpow_add hA',
    mul_assoc r (A^(1/250:ℝ)),← Real.rpow_add hA']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le

theorem short_seed_main {β r A Θ s : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hΘ : 0 ≤ Θ)
    (hs : 0 ≤ s) (hβ : 1 ≤ β) (j m : ℕ)
    (hClock : s/(β^2*A/r^3) ≤ Θ*r^3*A^(-(1/10:ℝ))) :
    (cutDepth (upperTotalSpan r A j m) (upperTriangleWidth r A j m):ℝ)*s/(β^2*A/r^3) ≤
      21*triangleDepthConstant*((j:ℝ)+1)*((m:ℝ)+1)^2*Θ*r^3*A^(-(1/50:ℝ)) := by
  rw [mul_div_assoc]
  calc
    _ ≤ (triangleDepthConstant*(1+Real.log A)*((j:ℝ)+1)*((m:ℝ)+1)^2)
          *(Θ*r^3*A^(-(1/10:ℝ))) :=
      mul_le_mul (triangle_depth_scale hr hA j m) hClock (by positivity)
        (by unfold triangleDepthConstant; positivity [Real.log_nonneg hA])
    _ = (triangleDepthConstant*((j:ℝ)+1)*((m:ℝ)+1)^2*Θ*r^3)*
          ((1+Real.log A)*A^(-(1/10:ℝ))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (short_seed_log_gain hA) (by unfold triangleDepthConstant; positivity)).trans_eq (by ring)

theorem short_seed_terminal {β r A Θ : ℝ} (hβ : 1 ≤ β) (hr : 0 < r) (hA : 1 ≤ A)
    (hΘ : 0 ≤ Θ) (j m : ℕ) :
    Θ*width r A*upperTriangleTerminal r A j m*width r A ≤ 4*Θ*r^3*A^(-(1/50:ℝ)) := by
  calc
    _ = Θ*(upperTriangleTerminal r A j m*(width r A)^2) := by ring
    _ ≤ Θ*(4*β^2/(β^2*A/r^3)) := mul_le_mul_of_nonneg_left
      (terminal_unary_scale (zero_lt_one.trans_le hβ) hr hA j m) hΘ
    _ = (4*Θ*r^3)*A^(-(1:ℝ)) := by
      rw [Real.rpow_neg_one]
      have hβ' := zero_lt_one.trans_le hβ
      have hA' := zero_lt_one.trans_le hA
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)

end
end SKSharp.UpperFlank
