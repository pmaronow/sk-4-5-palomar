module
public import UShortTriangleScale

@[expose] public section

namespace SKSharp.UpperFlank
noncomputable section

theorem upper_triangle_terminal_le {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (j m : ℕ) :
    upperTriangleTerminal r A j m ≤ 4*r/A^3 := by
  have hJ : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  unfold upperTriangleTerminal
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  calc
    _ ≤ A^upperShiftExponent := pow_le_pow_right₀ hA (by norm_num [upperShiftExponent])
    _ ≤ A^upperShiftExponent*((j:ℝ)+1)^17 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem width_le_radius_mul {r A : ℝ} (hr : 0 ≤ r) (hA : 1 ≤ A) :
    width r A ≤ r*A := by
  unfold width
  apply mul_le_mul_of_nonneg_left _ hr
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (89/100:ℝ) ≤ 1)

theorem terminal_normalized_scale {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (j m : ℕ) :
    upperTriangleTerminal r A j m * width r A ≤ 4*r^2 := by
  have hA₀ := zero_lt_one.trans_le hA
  have h := mul_le_mul (upper_triangle_terminal_le hr hA j m) (width_le_radius_mul hr.le hA)
    (by unfold width; positivity) (by positivity)
  have he : (4*r/A^3)*(r*A) = (4*r^2)/A^2 := by
    field_simp
  exact h.trans (he.le.trans (div_le_self (by positivity) (one_le_pow₀ hA)))

theorem terminal_unary_scale {β r A : ℝ} (hβ : 0 < β) (hr : 0 < r) (hA : 1 ≤ A) (j m : ℕ) :
    upperTriangleTerminal r A j m * (width r A)^2 ≤ 4*β^2/(β^2*A/r^3) := by
  have hA₀ := zero_lt_one.trans_le hA
  have h := mul_le_mul (upper_triangle_terminal_le hr hA j m)
    (pow_le_pow_left₀ (by unfold width; positivity) (width_le_radius_mul hr.le hA) 2)
    (sq_nonneg _) (by positivity)
  refine h.trans_eq ?_
  field_simp

theorem terminal_mixed_scale {β r A H : ℝ} (hβ : 0 < β) (hr : 0 < r) (hA : 1 ≤ A)
    (hH : 0 ≤ H) (hHW : H ≤ width r A) (j m : ℕ) :
    upperTriangleTerminal r A j m * H * (width r A)^2 ≤ 4*β^2 * width r A/(β^2*A/r^3) := by
  calc
    _ = (upperTriangleTerminal r A j m * (width r A)^2)*H := by ring
    _ ≤ (4*β^2/(β^2*A/r^3))*width r A :=
      mul_le_mul (terminal_unary_scale hβ hr hA j m) hHW hH (by positivity)
    _ = _ := by ring

end
end SKSharp.UpperFlank
