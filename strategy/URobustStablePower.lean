module
public import StablePowers

@[expose] public section

namespace SKSharp
noncomputable section

theorem robustStablePower {x ρ β d W : ℝ} (hx : 1 ≤ x)
    (hρ : x^(-(1/6-1/100000:ℝ)) ≤ ρ) (h₁ : ρ ≤ 1)
    (hβ : β ≤ x^(1/10000000:ℝ)) (hd : 0 ≤ d)
    (hCoarse : ρ*d ≤ x^(1/10000000:ℝ)*x^(-(4/5:ℝ)))
    (hWidth : W ≤ x^(1/10000000:ℝ)*ρ^(-(1/5:ℝ))*
      (1+(1+ρ*d/x^(-(4/5:ℝ)))^(1/5:ℝ)))
    (hTrace : ρ*d ≤ x^(1/10000000:ℝ)*x⁻¹+x^(1/10000000:ℝ)*
      ((x*(x^(-(4/25:ℝ))/β))⁻¹+W/(x*ρ))) :
    ρ*d ≤ 5*x^(-(4/5:ℝ))*(ρ/(x^(-(1/5:ℝ)))^2)^(-(1/1000000:ℝ)) := by
  let e : ℝ := 1/6-1/100000
  let k : ℝ := 1/10000000
  let z := x^k
  have hx₀ := zero_lt_one.trans_le hx
  have hρ₀ := (Real.rpow_pos_of_pos hx₀ _).trans_le hρ
  have hz : 1 ≤ z := Real.one_le_rpow hx (by norm_num [k])
  have hP : 0 < x^(-(4/5:ℝ)) := by positivity
  have hD : 1 ≤ 1+ρ*d/x^(-(4/5:ℝ)) := le_add_of_nonneg_right (by positivity)
  have hRoot : 1+(1+ρ*d/x^(-(4/5:ℝ)))^(1/5:ℝ) ≤ 3*z := by
    have h := Real.rpow_le_rpow_of_exponent_le hD (by norm_num : (1/5:ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    have hCo : ρ*d/x^(-(4/5:ℝ)) ≤ z := (div_le_iff₀ hP).2 hCoarse
    linarith only [h,hCo,hz]
  have hρPow : ρ^(-(1/5:ℝ)) ≤ x^(e/5) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx₀ _) hρ
      (by norm_num : -(1/5:ℝ) ≤ 0)).trans_eq ?_
    rw [← Real.rpow_mul hx₀.le]
    change x^(-e*-(1/5:ℝ)) = _
    ring_nf
  have hW : W ≤ 3*x^(e/5+2*k) := hWidth.trans (by
    change z*ρ^(-(1/5:ℝ))*(1+(1+ρ*d/x^(-(4/5:ℝ)))^(1/5:ℝ)) ≤ _
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hρPow (zero_le_one.trans hz)) hRoot
      (add_nonneg zero_le_one (Real.rpow_nonneg (zero_le_one.trans hD) _))
      (mul_nonneg (zero_le_one.trans hz) (Real.rpow_nonneg hx₀.le _))).trans_eq ?_
    unfold z
    rw [show e/5+2*k = k+e/5+k by ring,Real.rpow_add hx₀,Real.rpow_add hx₀]
    ring)
  have hInvρ : (x*ρ)⁻¹ ≤ x^(-1+e) := by
    have hi := (inv_anti₀ (mul_pos hx₀ (Real.rpow_pos_of_pos hx₀ (-e)))
      (mul_le_mul_of_nonneg_left hρ hx₀.le))
    refine hi.trans_eq ?_
    rw [show x*x^(-e) = x^(1:ℝ)*x^(-e) by rw [Real.rpow_one],
      ← Real.rpow_add hx₀,← Real.rpow_neg hx₀.le]
    ring_nf
  have hWρ : W/(x*ρ) ≤ 3*x^(-(4/5+1/100000:ℝ)) := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul hW hInvρ (inv_nonneg.mpr (mul_nonneg hx₀.le hρ₀.le))
      (by positivity)).trans ?_
    rw [mul_assoc,← Real.rpow_add hx₀]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [e,k])) (by norm_num)
  have hFloor : (x*(x^(-(4/25:ℝ))/β))⁻¹ ≤ x^(-(4/5+1/100000:ℝ)) := by
    rw [← mul_div_assoc,inv_div,div_eq_mul_inv,show x*x^(-(4/25:ℝ)) = x^(1:ℝ)*x^(-(4/25:ℝ)) by rw [Real.rpow_one],
      ← Real.rpow_add hx₀,← Real.rpow_neg hx₀.le]
    refine (mul_le_mul_of_nonneg_right hβ (Real.rpow_nonneg hx₀.le _)).trans ?_
    rw [← Real.rpow_add hx₀]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hInv : x⁻¹ ≤ x^(-(4/5+1/100000:ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hLarge : ρ*d ≤ 5*x^(-(4/5+1/1000000:ℝ)) := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hInv (zero_le_one.trans hz))
      (mul_le_mul_of_nonneg_left (add_le_add hFloor hWρ) (zero_le_one.trans hz))
    change ρ*d ≤ z*x⁻¹+z*((x*(x^(-(4/25:ℝ))/β))⁻¹+W/(x*ρ)) at hTrace
    refine (hTrace.trans h).trans ?_
    have he : z*x^(-(4/5+1/100000:ℝ))+
        z*(x^(-(4/5+1/100000:ℝ))+3*x^(-(4/5+1/100000:ℝ))) =
        5*x^(k+(-(4/5+1/100000:ℝ))) := by
      rw [Real.rpow_add hx₀]
      unfold z
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [k])) (by norm_num)
  let A := ρ/(x^(-(1/5:ℝ)))^2
  have hA₀ : 0 < A := by unfold A; positivity
  have hA : A ≤ x := by
    unfold A
    rw [← Real.rpow_mul_natCast hx₀.le,div_eq_mul_inv,← Real.rpow_neg hx₀.le]
    exact (mul_le_of_le_one_left (by positivity) h₁).trans
      ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : -(-(1/5:ℝ)*((2:ℕ):ℝ)) ≤ 1)).trans_eq
        (Real.rpow_one _))
  refine hLarge.trans ?_
  change 5*x^(-(4/5+1/1000000:ℝ)) ≤ 5*x^(-(4/5:ℝ))*A^(-(1/1000000:ℝ))
  rw [neg_add,Real.rpow_add hx₀,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hA₀ hA (by norm_num : -(1/1000000:ℝ) ≤ 0))
      (Real.rpow_nonneg hx₀.le _)) (by norm_num)

end
end SKSharp
