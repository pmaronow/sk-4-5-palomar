module
public import UShortRecoverScale

@[expose] public section

open SKUpper

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1200000 in
theorem long_recovery_scale {r A M V F : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hM : r^(-(3:ℝ))*A ≤ M) (hV : 0 ≤ V) (hF : 0 ≤ F)
    (hLog : F ≤ A^(1/1000:ℝ)) (hAbs : 4 ≤ A^(3/200:ℝ))
    (hRecovery :
      let H := rankWidth r A
      let B := r*A^(49/50:ℝ)
      let ρ := r^2*A
      let P := r^4
      ρ/2*V ≤ F*(2*H/M+P*A^(-(3/100:ℝ))+P*A^(-(1/100:ℝ))+B*H*V)+
        ρ/16*V+F*P*A^(-(3/1000:ℝ)) + (ρ/2)*H^2*A^(-(20:ℝ))) :
    (r^2*A)*V ≤ 32*r^4*A^(-(1/500:ℝ)) := by
  let H := rankWidth r A
  let B := r*A^(49/50:ℝ)
  let ρ := r^2*A
  let P := r^4
  let W := P*A^(-(1/500:ℝ))
  have hA₀ := zero_lt_one.trans_le hA
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hB : 0 < B := mul_pos hr (Real.rpow_pos_of_pos hA₀ _)
  have hP : 0 < P := pow_pos hr _
  have hM₀ : 0 < r^(-(3:ℝ))*A := by positivity
  have hPow (a : ℝ) (ha : 1/1000+a ≤ -(1/500:ℝ)) : F*(P*A^a) ≤ W := by
    calc
      _ ≤ A^(1/1000:ℝ)*(P*A^a) := mul_le_mul_of_nonneg_right hLog (by positivity)
      _ = P*A^(1/1000+a:ℝ) := by rw [Real.rpow_add hA₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA ha) hP.le
  have hMass : H/M ≤ P*A^(-(249/250:ℝ)) := by
    calc
      _ ≤ H/(r^(-(3:ℝ))*A) := div_le_div_of_nonneg_left hH.le hM₀ hM
      _ = _ := by
        unfold H rankWidth P
        rw [Real.rpow_neg hr.le,div_eq_mul_inv,mul_inv,inv_inv,← Real.rpow_neg_one A]
        have he : A^(1/250:ℝ)*A^(-1:ℝ) = A^(-(249/250:ℝ)) := by
          rw [← Real.rpow_add hA₀,show (1/250:ℝ)+(-1) = -(249/250) by norm_num]
        rw [show r^(3:ℝ)=r^3 by norm_num,← he]
        ring
  have hPrice : F*(2*H/M+P*A^(-(3/100:ℝ))+P*A^(-(1/100:ℝ))) ≤ 4*W := by
    have h₁ := (mul_le_mul_of_nonneg_left hMass hF).trans (hPow _ (by norm_num))
    have h₂ := hPow (-(3/100)) (by norm_num)
    have h₃ := hPow (-(1/100)) (by norm_num)
    linear_combination (norm := ring_nf) 2*h₁+h₂+h₃; norm_num
  have hFdb : F*(B*H*V) ≤ ρ*V/4 := by
    calc
      _ ≤ A^(1/1000:ℝ)*(B*H*V) := mul_le_mul_of_nonneg_right hLog (by positivity)
      _ = A^(-(3/200:ℝ))*(ρ*V) := by
        unfold B H rankWidth ρ
        have hAeq : A^(1/1000:ℝ)*A^(49/50:ℝ)*A^(1/250:ℝ) = A^(-(3/200:ℝ))*A := by
          rw [← Real.rpow_add hA₀,← Real.rpow_add hA₀]
          have hOne : A = A^(1:ℝ) := (Real.rpow_one A).symm
          calc
            _ = A^(-(3/200:ℝ)+(1:ℝ)) := by norm_num
            _ = A^(-(3/200:ℝ))*A^(1:ℝ) := Real.rpow_add hA₀ _ _
            _ = _ := congrArg (A^(-(3/200:ℝ))*·) hOne.symm
        linear_combination r^2*V*hAeq
      _ ≤ _ := by
        have hi : A^(-(3/200:ℝ)) ≤ 1/4 := by
          rw [Real.rpow_neg hA₀.le,one_div]
          exact inv_anti₀ (by norm_num) hAbs
        exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ ρ*V)).trans_eq (by ring)
  have hMiss : (ρ/2)*H^2*A^(-(20:ℝ)) ≤ W := by
    have hEq : (ρ/2)*H^2*A^(-(20:ℝ)) = (P/2)*A^(-(2374/125:ℝ)) := by
      unfold ρ H rankWidth P
      rw [mul_pow,← Real.rpow_natCast (A^(1/250:ℝ)) 2,← Real.rpow_mul hA₀.le]
      have he : A*A^((1/250:ℝ)*(2:ℕ))*A^(-(20:ℝ)) = A^(-(2374/125:ℝ)) := by
        nth_rw 1 [← Real.rpow_one A]
        rw [← Real.rpow_add hA₀,← Real.rpow_add hA₀,
          show (1:ℝ)+1/250*(2:ℕ)+ -(20:ℝ)=-(2374/125:ℝ) by norm_num]
      linear_combination (r^4/2)*he
    rw [hEq]
    exact mul_le_mul (div_le_self hP.le (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (Real.rpow_nonneg hA₀.le _) hP.le
  have hLocal : F*P*A^(-(3/1000:ℝ)) ≤ W := by
    rw [mul_assoc]
    exact hPow _ (by norm_num)
  change ρ/2*V ≤ F*(2*H/M+P*A^(-(3/100:ℝ))+P*A^(-(1/100:ℝ))+B*H*V)+
      ρ/16*V+F*P*A^(-(3/1000:ℝ))+(ρ/2)*H^2*A^(-(20:ℝ)) at hRecovery
  have hFin : ρ*V ≤ 32*W := by
    linear_combination (norm := ring_nf) (16/3)*(hRecovery+hPrice+hFdb+hLocal+hMiss); norm_num
  simpa only [W,P,ρ,mul_assoc] using hFin

end
end SKSharp.UpperFlank
