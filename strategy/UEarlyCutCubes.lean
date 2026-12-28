module
public import UEarlyCutScale

@[expose] public section

namespace SKSharp.UpperFlank
noncomputable section

private theorem cutReal_power_norm (x : ℝ) (hx : 0 ≤ x) (a : ℝ) (n : ℕ) :
    (x^a)^n = x^(a*(n:ℝ)) := by
  rw [← Real.rpow_natCast (x^a),← Real.rpow_mul hx]

set_option maxHeartbeats 1850000 in
theorem curvature_hull_cube {r A Z v C F c K : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hZ : 1 ≤ Z)
    (hv : 0 < v) (hv₁ : v ≤ 1) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hCount : c ≤ C*v/(r*A^(49/50:ℝ)*Z)) (hBV : K ≤ F*r^2*A^(-(2/3:ℝ))) :
    let b := r*A^(49/50:ℝ)*Z
    let τ := r^3*A^(3/2:ℝ)*Z^(5/2:ℝ)
    let L := Real.sqrt (c*(8/(3*b)*(2*τ*c+2*K)))
    2*A*L^2/v ≤ 16*C*(C+F)*(A^(-(1/250:ℝ))*Z^(-(1/3:ℝ))) := by
  intro b τ L
  have hAp := zero_lt_one.trans_le hA
  have hZp := zero_lt_one.trans_le hZ
  have hb : 0 < b := by unfold b; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  have hCore : A*τ/b^3 = A^(-(11/25:ℝ))*Z^(-(1/2:ℝ)) := by
    unfold τ b
    rw [mul_pow,mul_pow,cutReal_power_norm A hAp.le]
    norm_num only [Nat.cast_ofNat,show (49/50:ℝ)*3=147/50 by norm_num]
    rw [← Real.rpow_natCast Z 3]
    calc
      _ = (A*A^(3/2:ℝ)/A^(147/50:ℝ))*(Z^(5/2:ℝ)/Z^(3:ℝ)) := by
        field_simp ; ring
      _ = _ := by
        conv_lhs => lhs; lhs; lhs; rw [← Real.rpow_one A]
        rw [← Real.rpow_add hAp,← Real.rpow_sub hAp,← Real.rpow_sub hZp]
        norm_num
  have hCoreK : A*(F*r^2*A^(-(2/3:ℝ)))/b^2 = F*A^(-(122/75:ℝ))*Z^(-(2:ℝ)) := by
    unfold b
    rw [mul_pow,mul_pow,cutReal_power_norm A hAp.le]
    norm_num only [Nat.cast_ofNat,show (49/50:ℝ)*2=49/25 by norm_num]
    rw [← Real.rpow_natCast Z 2,Nat.cast_ofNat]
    calc _ = F*(A*A^(-(2/3:ℝ))/A^(49/25:ℝ))*(1/Z^(2:ℝ)) := by field_simp
      _ = _ := by
        conv_lhs => lhs; rhs; lhs; lhs; rw [← Real.rpow_one A]
        rw [← Real.rpow_add hAp,← Real.rpow_sub hAp,one_div,← Real.rpow_neg hZp.le]
        norm_num
  have hScale₁ : A*τ/b^3 ≤ A^(-(1/250:ℝ))*Z^(-(1/3:ℝ)) := by
    rw [hCore]
    exact mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num))
      (Real.rpow_nonneg hZp.le _) (Real.rpow_nonneg hAp.le _)
  have hScale₂ : A*K/b^2 ≤ F*(A^(-(1/250:ℝ))*Z^(-(1/3:ℝ))) := by
    calc _ ≤ A*(F*r^2*A^(-(2/3:ℝ)))/b^2 := by gcongr
      _ = _ := hCoreK
      _ ≤ _ := by
        have hA' := Real.rpow_le_rpow_of_exponent_le hA
          (by norm_num : -(122/75:ℝ) ≤ -(1/250))
        have hZ' := Real.rpow_le_rpow_of_exponent_le hZ
          (by norm_num : -(2:ℝ) ≤ -(1/3))
        rw [mul_assoc]
        gcongr
  rw [show L^2 = c*(8/(3*b)*(2*τ*c+2*K)) from Real.sq_sqrt (by positivity)]
  calc
    _ ≤ 2*A*((C*v/b)*(8/(3*b)*(2*τ*(C*v/b)+2*K)))/v := by gcongr
    _ = (32/3:ℝ)*C*(C*(A*τ/b^3)*v+A*K/b^2) := by field_simp ; ring
    _ ≤ (32/3:ℝ)*C*(C*(A^(-(1/250:ℝ))*Z^(-(1/3:ℝ)))+
          F*(A^(-(1/250:ℝ))*Z^(-(1/3:ℝ)))) := by
      have hTerm := (mul_le_of_le_one_right (by positivity : 0 ≤ A*τ/b^3) hv₁).trans hScale₁
      rw [mul_assoc C (A*τ/b^3) v]
      gcongr
    _ ≤ _ := by
      have h := mul_nonneg (mul_nonneg hC (add_nonneg hC hF))
        (by positivity : 0 ≤ A^(-(1/250:ℝ))*Z^(-(1/3:ℝ)))
      nlinarith only [h]

set_option maxHeartbeats 1800000 in
theorem height_hull_cube {r A v C F c K : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hv : 0 < v)
    (hv₁ : v ≤ 1) (hvA : A^(-(501/500:ℝ)) ≤ v)
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hCount : c ≤ C*v/Real.sqrt (r^2*A)) (hBV : K ≤ F*r^2*A^(-(2/3:ℝ))) :
    let ρ := r^2*A
    let τ := r^3*A^(499/500:ℝ)
    let L := 8/ρ*(2*τ*c+K)
    2*A*L^2/v ≤ 1280*(C+F)^2*A^(-(1/250:ℝ)) := by
  intro ρ τ L
  have hAp := zero_lt_one.trans_le hA
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  have hScale₁ : A*τ^2/ρ^3 = A^(-(1/250:ℝ)) := by
    unfold τ ρ
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,cutReal_power_norm A hAp.le  _ 2]
    norm_num only [Nat.cast_ofNat,show (3:ℕ)*2=6 by decide,show (2:ℕ)*3=6 by decide,
      show (499/500:ℝ)*2=499/250 by norm_num]
    rw [← Real.rpow_natCast A 3,Nat.cast_ofNat]
    calc _ = A*A^(499/250:ℝ)/A^(3:ℝ) := by field_simp
      _ = _ := by
        conv_lhs => lhs; lhs; rw [← Real.rpow_one A]
        rw [← Real.rpow_add hAp,← Real.rpow_sub hAp]
        norm_num
  have hScale₂ : A*K^2/(ρ^2*v) ≤ F^2*A^(-(1/250:ℝ)) := by
    calc
      _ ≤ A*(F*r^2*A^(-(2/3:ℝ)))^2/(ρ^2*A^(-(501/500:ℝ))) := by
        gcongr
      _ = F^2*A^(-(1997/1500:ℝ)) := by
        unfold ρ
        rw [mul_pow,mul_pow,mul_pow,cutReal_power_norm A hAp.le _ 2]
        norm_num only [Nat.cast_ofNat,show -(2/3:ℝ)*2=-(4/3) by norm_num]
        rw [← Real.rpow_natCast A 2,Nat.cast_ofNat]
        calc _ = F^2*(A*A^(-(4/3:ℝ))/(A^(2:ℝ)*A^(-(501/500:ℝ)))) := by field_simp
          _ = _ := by
            conv_lhs => rhs; lhs; lhs; rw [← Real.rpow_one A]
            rw [← Real.rpow_add hAp,← Real.rpow_add hAp,← Real.rpow_sub hAp]
            norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (sq_nonneg _)
  have hSquare : (2*τ*c+K)^2 ≤ 2*((2*τ*c)^2+K^2) := by
    nlinarith only [sq_nonneg (2*τ*c-K)]
  have hCountSq := pow_le_pow_left₀ hc hCount 2
  rw [div_pow,mul_pow,Real.sq_sqrt hρ.le] at hCountSq
  calc
    _ = 128*A/(ρ^2*v)*(2*τ*c+K)^2 := by unfold L; ring
    _ ≤ 128*A/(ρ^2*v)*(2*((2*τ*c)^2+K^2)) :=
      mul_le_mul_of_nonneg_left hSquare (by positivity)
    _ = 1024*(A*τ^2/(ρ^2*v))*c^2+256*(A*K^2/(ρ^2*v)) := by ring
    _ ≤ 1024*(A*τ^2/(ρ^2*v))*(C^2*v^2/ρ)+256*(F^2*A^(-(1/250:ℝ))) := by gcongr
    _ = 1024*C^2*(A*τ^2/ρ^3)*v+256*F^2*A^(-(1/250:ℝ)) := by field_simp
    _ ≤ _ := by
      rw [hScale₁]
      have hV := mul_le_of_le_one_right (by positivity : 0 ≤ 1024*C^2*A^(-(1/250:ℝ))) hv₁
      have hACF := mul_nonneg (mul_nonneg hC hF) (Real.rpow_nonneg hAp.le (-(1/250:ℝ)))
      have hAC := mul_nonneg (sq_nonneg C) (Real.rpow_nonneg hAp.le (-(1/250:ℝ)))
      have hAF := mul_nonneg (sq_nonneg F) (Real.rpow_nonneg hAp.le (-(1/250:ℝ)))
      nlinarith only [hV,hACF,hAC,hAF]

end
end SKSharp.UpperFlank
