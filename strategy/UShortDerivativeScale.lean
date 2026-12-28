module
public import UShortSeedScale
public import UShortIteration

@[expose] public section

namespace SKSharp.UpperFlank
noncomputable section

def triangleDepthConstant : ℝ := 300+(2*(5*upperShiftExponent+52):ℕ)

theorem triangle_depth_scale {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (j m : ℕ) :
    (cutDepth (upperTotalSpan r A j m) (upperTriangleWidth r A j m):ℝ) ≤
      triangleDepthConstant*(1+Real.log A)*((j:ℝ)+1)*((m:ℝ)+1)^2 := by
  let x := (j:ℝ)+1
  let y := (m:ℝ)+1
  let z := 1+Real.log A
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hy : 1 ≤ y := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hz : 1 ≤ z := le_add_of_nonneg_right (Real.log_nonneg hA)
  have hxy := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ (n:=2) hy)
  have hb : 0 ≤ z*x*y^2 := by positivity
  have hOne : 1 ≤ z*x*y^2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hz hx) (one_le_pow₀ hy)
  have hY : y^2 ≤ z*x*y^2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hz hx)
  have hy' : (m:ℝ) ≤ y^2 := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
    (le_self_pow₀ hy (by decide))
  have hZ : Real.log A ≤ z*x*y^2 := (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (zero_le_one.trans hz) hxy |>.trans_eq (mul_assoc _ _ _).symm)
  have hx' : Real.log x ≤ z*x*y^2 := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)).trans
    ((sub_le_self _ zero_le_one).trans (by
      have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans hx) hz) (sq_nonneg y)
      exact (le_mul_of_one_le_right (zero_le_one.trans hx) (one_le_pow₀ hy)).trans h))
  have hDepth := upperTriangleDepth_count hr hA j m
  refine hDepth.trans ?_
  change 6+160*y^2+m+(2*(5*upperShiftExponent+52):ℕ)*Real.log A+92*Real.log x ≤
    triangleDepthConstant*z*x*y^2
  unfold triangleDepthConstant
  nlinarith only [hb,hOne,hY,hy'.trans hY,
    mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg (α:=ℝ) (2*(5*upperShiftExponent+52))),hx']

theorem inverse_hard_clock_le {β r A : ℝ} (hβ : 1 ≤ β) (hr : 0 < r) (hA : 1 ≤ A) :
    1/(β^2*A/r^3) ≤ r^3/A := by
  have hβ' : 0 < β := zero_lt_one.trans_le hβ
  have hA' : 0 < A := zero_lt_one.trans_le hA
  rw [one_div_div]
  exact div_le_div_of_nonneg_left (by positivity) hA'
    (le_mul_of_one_le_left hA'.le (one_le_pow₀ hβ))

theorem normalized_main_clock_scale {β r A : ℝ} (hβ : 1 ≤ β) (hr : 0 < r) (hA : 1 ≤ A) :
    (A^4/width r A)/(β^2*A/r^3) ≤ r^2*A^3 := by
  have hW : 0 < width r A := by unfold width; positivity
  have hW' : r ≤ width r A := by
    unfold width
    exact le_mul_of_one_le_right hr.le (Real.one_le_rpow hA (by norm_num))
  rw [div_eq_mul_one_div]
  calc
    _ ≤ (A^4/r)*(r^3/A) := mul_le_mul
      (div_le_div_of_nonneg_left (by positivity) hr hW') (inverse_hard_clock_le hβ hr hA) (by positivity) (by positivity)
    _ = _ := by
      have hA' := zero_lt_one.trans_le hA
      field_simp

theorem unary_main_clock_scale {β r A : ℝ} (hβ : 1 ≤ β) (hr : 0 < r) (hA : 1 ≤ A) :
    1/(β^2*A/r^3) ≤ r^3*A^(-(1/10:ℝ)) := by
  refine (inverse_hard_clock_le hβ hr hA).trans ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)

theorem mixed_main_clock_scale {β r A : ℝ} (hβ : 1 ≤ β) (hr : 0 < r) (hA : 1 ≤ A) :
    width r A*A^(1/400:ℝ)/(β^2*A/r^3) ≤ rankWidth r A*r^3*A^(-(1/10:ℝ)) := by
  rw [div_eq_mul_one_div]
  refine (mul_le_mul_of_nonneg_left (inverse_hard_clock_le hβ hr hA) (by unfold width; positivity)).trans ?_
  have h : 0 < A := zero_lt_one.trans_le hA
  unfold width rankWidth
  rw [div_eq_mul_inv,← Real.rpow_neg_one]
  calc
    _ = r*r^3*A^(89/100+1/400-1:ℝ) := by rw [Real.rpow_sub h,Real.rpow_one,Real.rpow_add h]; ring
    _ ≤ r*r^3*A^(1/250-1/10:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)
    _ = _ := by rw [show (1/250-1/10:ℝ) = 1/250+(-(1/10)) by ring,Real.rpow_add h]; ring

theorem short_seed_log_gain {A : ℝ} (hA : 1 ≤ A) :
    (1+Real.log A)*A^(-(1/10:ℝ)) ≤ 21*A^(-(1/50:ℝ)) := by
  have hA' := zero_lt_one.trans_le hA
  have hLog : 1+Real.log A ≤ 21*A^(1/20:ℝ) := by
    have h := Real.log_le_rpow_div hA'.le (by norm_num : (0:ℝ) < 1/20)
    linarith only [h,Real.one_le_rpow hA (by norm_num : (0:ℝ) ≤ 1/20)]
  refine (mul_le_mul_of_nonneg_right hLog (Real.rpow_nonneg hA'.le _)).trans ?_
  rw [mul_assoc,← Real.rpow_add hA']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by norm_num)

end
end SKSharp.UpperFlank
