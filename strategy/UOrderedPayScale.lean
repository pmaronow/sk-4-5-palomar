module
public import UPairCountScale

@[expose] public section

open SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem ordered_pin_scale {r A β v K m : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hβ : 1 ≤ β)
    (hK : 0 ≤ K) (hv : 0 < v) (hWidth : rankWidth r A ≤ v)
    (hCount : m ≤ K*(1+v/rankWidth r A)) :
    ((recoveryDepth A:ℝ)*m)*(64*(r^2*A)/((β^2*A/r^3)*v)) ≤
      (5248*shortLogConstant 1*K)*r^4*A^(-(1/1000:ℝ)) := by
  let H := rankWidth r A
  let L := shortLogConstant 1
  have hA₀ := zero_lt_one.trans_le hA
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hβ₀ := zero_lt_one.trans_le hβ
  have hCount' : m ≤ 2*K*(v/H) := by
    have h : 1 ≤ v/H := (le_div_iff₀ hH).mpr (by simpa only [one_mul] using hWidth)
    have h' := mul_le_mul_of_nonneg_left (add_le_add_left h (v/H)) hK
    linarith only [hCount,h']
  have hLog : (recoveryDepth A:ℝ) ≤ 41*L*A^(1/1000:ℝ) := by
    refine (recoveryDepth_count hA).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using short_log_power hA 1) (by norm_num)
  have hPos : 0 ≤ (64*(r^2*A)/((β^2*A/r^3)*v)) := by positivity
  have hInv : β⁻¹^2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hβ₀.le) (inv_le_one_of_one_le₀ hβ)
  calc
    _ ≤ ((41*L*A^(1/1000:ℝ))*(2*K*(v/H)))*(64*(r^2*A)/((β^2*A/r^3)*v)) := by
      apply mul_le_mul_of_nonneg_right _ hPos
      refine (mul_le_mul_of_nonneg_left hCount' (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right hLog (by positivity)
    _ = (5248*L*K)*r^4*(β⁻¹^2*A^(-(3/1000:ℝ))) := by
      unfold H rankWidth
      have hPow : A^(-(3/1000:ℝ))*A^(1/250:ℝ) = A^(1/1000:ℝ) := by rw [← Real.rpow_add hA₀]; norm_num
      rw [← hPow]
      field_simp
      ring
    _ ≤ (5248*L*K)*r^4*A^(-(3/1000:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold L shortLogConstant; positivity)
      exact mul_le_of_le_one_left (by positivity) hInv
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num))
      (by unfold L shortLogConstant; positivity)

theorem ordered_omission_scale {r A v m : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hv₁ : v ≤ 1)
    (hMass : m ≤ 2*v*A^(-(20:ℝ))) :
    (r^2*A/2)*(rankWidth r A)^2*m ≤ r^4*A^(-(1/1000:ℝ)) := by
  have hA₀ := zero_lt_one.trans_le hA
  calc
    _ ≤ (r^2*A/2)*(rankWidth r A)^2*(2*v*A^(-(20:ℝ))) := mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = v*r^4*A^(-(2374/125:ℝ)) := by
      unfold rankWidth
      have hPow : A^(1/125:ℝ)*A^(-(20:ℝ))*A = A^(-(2374/125:ℝ)) := by
        rw [← Real.rpow_add hA₀,← Real.rpow_add_one hA₀.ne']; norm_num
      rw [mul_pow,← Real.rpow_mul_natCast hA₀.le,show (1/250:ℝ)*(2:ℕ)=1/125 by norm_num]
      rw [← hPow]
      ring
    _ ≤ r^4*A^(-(2374/125:ℝ)) := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hv₁
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)

theorem ordered_tail_scale {r A C T : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hTail : T ≤ C*r^2*A^(-(1001/1000:ℝ))) :
    (r^2*A)*T ≤ C*r^4*A^(-(1/1000:ℝ)) := by
  have hA₀ := zero_lt_one.trans_le hA
  refine (mul_le_mul_of_nonneg_left hTail (by positivity : 0 ≤ r^2*A)).trans_eq ?_
  have he : A^(-(1001/1000:ℝ))*A = A^(-(1/1000:ℝ)) := by
    rw [← Real.rpow_add_one hA₀.ne']; norm_num
  rw [← he]
  ring

end
end SKSharp.UpperFlank
