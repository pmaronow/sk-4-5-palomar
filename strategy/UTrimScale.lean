module
public import UDiscardScale

@[expose] public section

open SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def trimPriceConstant (β C : ℝ) : ℝ :=
  102400*(C+1)*(1+β^2)^(1/100:ℝ)+512*4^(2/3:ℝ)*(2*(C+1)^3)^(1/3:ℝ)

set_option maxHeartbeats 2000000 in
theorem trim_price_scale {β r A v C R : ℝ}
    (hβ : 1 ≤ β) (hr : 0 < r) (hA : 1 ≤ A) (hAv : A^(-(501/500:ℝ)) ≤ v)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hR' : R ≤ C*v) (hSide : r*A^(19/10:ℝ) ≤ 1) :
    let H := rankWidth r A
    let W := width r A
    let M := β^2*A*v/r^3
    let n := 1+R/W
    let mass := 2*(W/flankFactor A v)*n
    1024*n/M*Real.log (1+mass*H^2*M/(512*n)) +
      (512*4^(2/3:ℝ))*M^(-(2/3:ℝ))*(R+W)^(2/3:ℝ)*mass^(1/3:ℝ) ≤
      trimPriceConstant β C*r^2*A^(-(1001/1000:ℝ)) := by
  let H := rankWidth r A
  let W := width r A
  let M := β^2*A*v/r^3
  let n := 1+R/W
  let F := flankFactor A v
  let mass := 2*(W/F)*n
  let K := C+1
  have hβ₀ : 0 < β := zero_lt_one.trans_le hβ
  have hβ2 : 1 ≤ β^2 := one_le_pow₀ hβ
  have hA₀ := zero_lt_one.trans_le hA
  have hv := (Real.rpow_pos_of_pos hA₀ _).trans_le hAv
  have hW : 0 < W := by unfold W width; positivity
  have hF : 0 < F := by unfold F flankFactor; positivity
  have hM : 0 < M := by unfold M; positivity
  have hM' : A*v/r^3 ≤ M := by
    unfold M
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hA₀.le hv.le) hβ2
  have hn : 0 < n := by unfold n; positivity
  have hMass : 0 ≤ mass := by unfold mass; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hWv : W ≤ v := by
    refine le_trans ?_ hAv
    rw [Real.rpow_neg hA₀.le,← one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hA₀ (501/500:ℝ))).mpr
    unfold W width
    rw [mul_assoc,← Real.rpow_add hA₀]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le).trans hSide
  have hCountU : n ≤ K*v/W := by
    apply (le_div_iff₀ hW).mpr
    have he : n*W = W+R := by unfold n; field_simp
    rw [he]
    unfold K
    linarith only [hWv,hR']
  have hCount : n/M ≤ K*r^2*A^(-(1023/1000:ℝ)) := by
    calc
      _ ≤ (K*v/W)/(A*v/r^3) := by
        exact div_le_div₀ (by positivity) hCountU (by positivity) hM'
      _ = K*r^2*A^(-(189/100:ℝ)) := by
        unfold W width
        rw [Real.rpow_neg hA₀.le]
        have he : A^(189/100:ℝ) = A^(89/100:ℝ)*A := by
          rw [show (189/100:ℝ) = 89/100+1 by norm_num,Real.rpow_add hA₀,Real.rpow_one]
        rw [he]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)
  have hLog : 1+mass*H^2*M/(512*n) ≤ (1+β^2)*A^2 := by
    have he : mass*H^2*M/(512*n) = β^2*A^(439/500:ℝ)/256 := by
      unfold mass M H W F rankWidth width flankFactor
      rw [mul_pow,← Real.rpow_mul_natCast hA₀.le]
      have hPow : A^(89/100:ℝ)*A^((1/250:ℝ)*(2:ℕ))*A =
          A^(51/50:ℝ)*A^(439/500:ℝ) := by
        rw [← Real.rpow_add hA₀,← Real.rpow_add hA₀,← Real.rpow_add_one hA₀.ne']
        norm_num
      field_simp
      norm_num at hPow ⊢
      linear_combination 512*hPow
    rw [he]
    have hAm : A^(439/500:ℝ) ≤ A^2 :=
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (439/500:ℝ) ≤ 2)).trans_eq
        (by norm_num)
    have hA2 : 1 ≤ A^2 := one_le_pow₀ hA
    have hh : β^2*A^(439/500:ℝ)/256 ≤ β^2*A^2 := by
      exact (div_le_self (by positivity) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left hAm (sq_nonneg _))
    calc
      _ ≤ A^2+β^2*A^2 := add_le_add hA2 hh
      _ = _ := by ring
  have hLength : R+W ≤ K*v := by unfold K; linarith only [hR',hWv]
  have hMassU : mass ≤ 2*K*v/F := by
    unfold mass
    refine (mul_le_mul_of_nonneg_left hCountU (by positivity)).trans_eq ?_
    field_simp
  have hShape : (R+W)^2*mass/M^2 ≤ 2*K^3*r^6*A^(-(3003/1000:ℝ)) := by
    calc
      _ ≤ (K*v)^2*(2*K*v/F)/(A*v/r^3)^2 := by
        gcongr
      _ = 2*K^3*r^6*A^(-(151/50:ℝ)) := by
        unfold F flankFactor
        rw [Real.rpow_neg hA₀.le]
        have he : A^(151/50:ℝ) = A^2*A^(51/50:ℝ) := by
          rw [show (151/50:ℝ) = 2+51/50 by norm_num,Real.rpow_add hA₀]
          norm_num
        rw [he]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)
  exact sharp_price_of_ratios hr hA hM hn hMass (by positivity) (sq_nonneg H)
    hK (by positivity) (by positivity) hCount hLog hShape

end
end SKSharp.UpperFlank
