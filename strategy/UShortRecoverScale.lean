module
public import UShortIteration

@[expose] public section

open SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def shortLogConstant (p : ℕ) : ℝ := (1+1000*((p:ℝ)+1))^p

theorem short_log_power {A : ℝ} (hA : 1 ≤ A) (p : ℕ) :
    (1+Real.log A)^p ≤ shortLogConstant p*A^(1/1000:ℝ) := by
  let e := (1/1000:ℝ)/((p:ℝ)+1)
  have hA₀ := zero_lt_one.trans_le hA
  have hp : 0 < (p:ℝ)+1 := by positivity
  have he : 0 < e := by unfold e; positivity
  have hLog := Real.log_le_rpow_div hA₀.le he
  have hA₁ : 1 ≤ A^e := Real.one_le_rpow hA he.le
  have hPow : 1+Real.log A ≤ (1+1000*((p:ℝ)+1))*A^e := by
    have hEq : A^e/e = (1000*((p:ℝ)+1))*A^e := by unfold e; field_simp
    rw [hEq] at hLog
    linarith only [hLog,hA₁]
  have hExp : e*(p:ℝ) ≤ 1/1000 := by
    unfold e
    have hh : (p:ℝ)/((p:ℝ)+1) ≤ 1 := (div_le_one hp).mpr (by linarith)
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1/1000)).trans_eq (mul_one _)
  calc
    _ ≤ ((1+1000*((p:ℝ)+1))*A^e)^p := pow_le_pow_left₀
      (add_nonneg zero_le_one (Real.log_nonneg hA)) hPow _
    _ = shortLogConstant p*A^(e*(p:ℝ)) := by rw [mul_pow,← Real.rpow_mul_natCast hA₀.le]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA hExp)
      (by unfold shortLogConstant; positivity)

theorem short_absorption_time {C : ℝ} (hC : 0 ≤ C) (p : ℕ) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A ≥ A₀,
      C*shortLogConstant p*A^(-(3/200:ℝ)) ≤ 1/4 := by
  let b := 1+4*C*shortLogConstant p
  let A₀ := b^(200/3:ℝ)
  have hK : 0 ≤ shortLogConstant p := by unfold shortLogConstant; positivity
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb₀ := zero_lt_one.trans_le hb
  have hA := Real.one_le_rpow hb (by norm_num : (0:ℝ) ≤ 200/3)
  refine ⟨A₀,hA,?_⟩
  intro A hAA
  have hbA : b ≤ A^(3/200:ℝ) :=
    (show A₀^(3/200:ℝ) = b by
      unfold A₀
      rw [← Real.rpow_mul hb₀.le,show (200/3:ℝ)*(3/200)=1 by norm_num,Real.rpow_one]).symm.le.trans
      (Real.rpow_le_rpow (zero_le_one.trans hA) hAA (by norm_num))
  rw [Real.rpow_neg (zero_le_one.trans (hA.trans hAA)),← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hA.trans hAA)) _)).mpr
  have hq : 4*C*shortLogConstant p ≤ A^(3/200:ℝ) := (le_add_of_nonneg_left zero_le_one).trans hbA
  linarith only [hq]

set_option maxHeartbeats 1400000 in
theorem short_recovery_scale {r A β C V : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hβ : 1 ≤ β)
    (hC : 0 ≤ C) (hV : 0 ≤ V) (p : ℕ)
    (hAbs : C*shortLogConstant p*A^(-(3/200:ℝ)) ≤ 1/4)
    (hRecovery :
      let H := rankWidth r A
      let b := r*A^(49/50:ℝ)
      let M := β^2*A/r^3
      r^2*A/2*V ≤ C*r^4*A^(-(1/1000:ℝ)) +
        C*(1+Real.log A)^p*(H*r^3*A^(-(1/100:ℝ))+r^4*A^(-(3/100:ℝ))+b*H*V+H/M)) :
    (r^2*A)*V ≤ 4*C*(1+3*shortLogConstant p)*r^4*A^(-(1/1000:ℝ)) := by
  let H := rankWidth r A
  let b := r*A^(49/50:ℝ)
  let M := β^2*A/r^3
  let L := shortLogConstant p
  let P := r^4*A^(-(1/1000:ℝ))
  let X := (r^2*A)*V
  have hA₀ := zero_lt_one.trans_le hA
  have hβ₀ := zero_lt_one.trans_le hβ
  have hLog := short_log_power hA p
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hb : 0 < b := by unfold b; positivity
  have hM : 0 < M := by unfold M; positivity
  have hL : 0 ≤ L := by unfold L shortLogConstant; positivity
  have hX : 0 ≤ X := by unfold X; positivity
  have hSeed : A^(1/1000:ℝ)*(H*r^3*A^(-(1/100:ℝ))) ≤ P := by
    unfold H rankWidth P
    calc
      _ = r^4*(A^(1/250:ℝ)*A^(-(1/100:ℝ))*A^(1/1000:ℝ)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hA₀,← Real.rpow_add hA₀]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)
  have hQuad : A^(1/1000:ℝ)*(r^4*A^(-(3/100:ℝ))) ≤ P := by
    unfold P
    rw [mul_left_comm,← Real.rpow_add hA₀]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)
  have hGap : A^(1/1000:ℝ)*(b*H*V) = A^(-(3/200:ℝ))*X := by
    unfold b H rankWidth X
    have hPow : (A^(49/50:ℝ)*A^(1/250:ℝ))*A^(1/1000:ℝ) = A^(-(3/200:ℝ))*A := by
      rw [← Real.rpow_add hA₀,← Real.rpow_add hA₀,← Real.rpow_add_one hA₀.ne']; norm_num
    calc
      _ = r^2*V*((A^(49/50:ℝ)*A^(1/250:ℝ))*A^(1/1000:ℝ)) := by ring
      _ = _ := by rw [hPow]; ring
  have hNoise : A^(1/1000:ℝ)*(H/M) ≤ P := by
    have hβ2 : 1 ≤ β^2 := one_le_pow₀ hβ
    have hM' : A/r^3 ≤ M := by
      unfold M
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hA₀.le hβ2) (by positivity)
    calc
      _ ≤ A^(1/1000:ℝ)*(H/(A/r^3)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hH.le (by positivity) hM') (by positivity)
      _ = r^4*A^(-(199/200:ℝ)) := by
        unfold H rankWidth
        have hPow : (A^(1/250:ℝ)*A^(1/1000:ℝ)) = A^(-(199/200:ℝ))*A := by
          rw [← Real.rpow_add hA₀,← Real.rpow_add_one hA₀.ne']; norm_num
        field_simp
        linear_combination hPow
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)
  have hCosts : C*(1+Real.log A)^p*(H*r^3*A^(-(1/100:ℝ))+r^4*A^(-(3/100:ℝ))+b*H*V+H/M) ≤
      C*L*(3*P+A^(-(3/200:ℝ))*X) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog hC)
      (by positivity)).trans ?_
    change C*(L*A^(1/1000:ℝ))*(H*r^3*A^(-(1/100:ℝ))+r^4*A^(-(3/100:ℝ))+b*H*V+H/M) ≤ _
    rw [← mul_assoc C L,mul_assoc (C*L)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_add,mul_add,mul_add,hGap]
    linarith only [hSeed,hQuad,hNoise]
  have hSmall : C*L*(3*P+A^(-(3/200:ℝ))*X) ≤ 3*C*L*P+X/4 := by
    have h := mul_le_mul_of_nonneg_right hAbs hX
    linarith only [h]
  have hRecovery' : X/2 ≤ C*P+3*C*L*P+X/4 := by
    rw [show X/2 = r^2*A/2*V by unfold X; ring]
    dsimp only at hRecovery
    rw [show C*r^4*A^(-(1/1000:ℝ)) = C*P by unfold P; ring] at hRecovery
    change r^2*A/2*V ≤ C*P+C*(1+Real.log A)^p*(H*r^3*A^(-(1/100:ℝ))+r^4*A^(-(3/100:ℝ))+b*H*V+H/M) at hRecovery
    calc
      _ ≤ _ := hRecovery
      _ ≤ C*P+(3*C*L*P+X/4) := add_le_add_right (hCosts.trans hSmall) (C*P)
      _ = _ := by ring
  calc
    X ≤ 4*C*(1+3*L)*P := by linarith only [hRecovery']
    _ = _ := by unfold P L; ring

end
end SKSharp.UpperFlank
