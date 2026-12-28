module
public import UDiscardScale

@[expose] public section

open SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def coarsePriceConstant (β : ℝ) : ℝ :=
  204800*(1+β^2)^(1/100:ℝ)+512*4^(2/3:ℝ)*200^(1/3:ℝ)

theorem upperSlope_eq {A v : ℝ} (hA : 0 < A) :
    upperSlope A v = A^(13/25:ℝ)*Real.sqrt v := by
  unfold upperSlope
  rw [Real.sqrt_mul hA.le,Real.sqrt_eq_rpow A]
  rw [← mul_assoc,← Real.rpow_add hA]
  norm_num

set_option maxHeartbeats 2000000 in
theorem coarse_price_scale {β r A v : ℝ}
    (hβ : 1 ≤ β) (hr : 0 < r) (hA : 1 ≤ A)
    (hAv : A^(-(501/500:ℝ)) ≤ v) (hv₁ : v ≤ 1) (hSide : r*A^(19/10:ℝ) ≤ 1) :
    let H := rankWidth r A
    let K := upperSlope A v
    let M := β^2*A*v/r^3
    let n := 2*v/(K*H)
    1 ≤ n ∧
    1024*n/M*Real.log (1+(2*v)*H^2*M/(512*n)) +
      (512*4^(2/3:ℝ))*M^(-(2/3:ℝ))*(10*v/K)^(2/3:ℝ)*(2*v)^(1/3:ℝ) ≤
      coarsePriceConstant β*r^2*A^(-(1001/1000:ℝ)) := by
  let H := rankWidth r A
  let K := upperSlope A v
  let M := β^2*A*v/r^3
  let n := 2*v/(K*H)
  have hβ₀ : 0 < β := zero_lt_one.trans_le hβ
  have hβ2 : 1 ≤ β^2 := one_le_pow₀ hβ
  have hA₀ := zero_lt_one.trans_le hA
  have hv := (Real.rpow_pos_of_pos hA₀ _).trans_le hAv
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hh : 0 < H := by unfold H rankWidth; positivity
  have hk : 0 < K := by change 0 < upperSlope A v; rw [upperSlope_eq hA₀]; positivity
  have hK : K = A^(13/25:ℝ)*Real.sqrt v := upperSlope_eq hA₀
  have hH : H = r*A^(1/250:ℝ) := rfl
  have hM : 0 < M := by unfold M; positivity
  have hM' : A*v/r^3 ≤ M := by
    unfold M
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hA₀.le hv.le) hβ2
  have hn : 0 < n := by unfold n; positivity
  have hSmall : r*A^(131/250:ℝ) ≤ Real.sqrt v := by
    rw [Real.sqrt_eq_rpow]
    refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg hA₀.le _) hAv (by norm_num))
    rw [← Real.rpow_mul hA₀.le,show -(501/500:ℝ)*(1/2) = -(501/1000:ℝ) by norm_num,
      Real.rpow_neg hA₀.le,← one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hA₀ _)).mpr
    rw [mul_assoc,← Real.rpow_add hA₀]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le).trans hSide
  have hKH : K*H ≤ v := by
    calc
      _ = (r*(A^(13/25:ℝ)*A^(1/250:ℝ)))*Real.sqrt v := by rw [hK,hH]; ring
      _ = (r*A^(131/250:ℝ))*Real.sqrt v := by rw [← Real.rpow_add hA₀]; norm_num
      _ ≤ (Real.sqrt v)^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hSmall hsv.le
      _ = v := Real.sq_sqrt hv.le
  have hn₁ : 1 ≤ n := by
    unfold n
    apply (le_div_iff₀ (mul_pos hk hh)).mpr
    rw [one_mul]
    linarith only [hKH,hv]
  have hInv : (Real.sqrt v)⁻¹ ≤ A^(501/1000:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hv.le]
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hA₀ _) hAv (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hA₀.le]
    norm_num
  have hCount : n/M ≤ 2*r^2*A^(-(1023/1000:ℝ)) := by
    have he : A^(381/250:ℝ) = (A^(13/25:ℝ)*A^(1/250:ℝ))*A := by
      rw [← Real.rpow_add hA₀,← Real.rpow_add_one hA₀.ne']; norm_num
    calc
      _ ≤ n/(A*v/r^3) := div_le_div_of_nonneg_left hn.le (by positivity) hM'
      _ = (2*r^2*A^(-(381/250:ℝ)))*(Real.sqrt v)⁻¹ := by
        unfold n
        rw [hK,hH,Real.rpow_neg hA₀.le,he]
        field_simp
      _ ≤ (2*r^2*A^(-(381/250:ℝ)))*A^(501/1000:ℝ) :=
        mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by rw [mul_assoc,← Real.rpow_add hA₀]; norm_num
  have hLog : 1+(2*v)*H^2*M/(512*n) ≤ (1+β^2)*A^2 := by
    have he : (2*v)*H^2*M/(512*n) = β^2*A^(383/250:ℝ)*v*Real.sqrt v/512 := by
      have hPow : A^(383/250:ℝ) = (A^(13/25:ℝ)*A^((1/250:ℝ)*(3:ℕ)))*A := by
        rw [← Real.rpow_add hA₀,← Real.rpow_add_one hA₀.ne']; norm_num
      unfold n
      have hCancel : (2*v)*H^2*M/(512*(2*v/(K*H))) = H^3*K*M/512 := by field_simp
      rw [hCancel,hK,hH,hPow]
      unfold M
      rw [mul_pow,← Real.rpow_mul_natCast hA₀.le]
      field_simp
    rw [he]
    have hS₁ : Real.sqrt v ≤ 1 := Real.sqrt_le_one.mpr hv₁
    have hAm : A^(383/250:ℝ) ≤ A^2 :=
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (383/250:ℝ) ≤ 2)).trans_eq
        (by norm_num)
    have hh' : β^2*A^(383/250:ℝ)*v*Real.sqrt v/512 ≤ β^2*A^2 := by
      apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 512)).trans
      apply (mul_le_of_le_one_right (by positivity) hS₁).trans
      apply (mul_le_of_le_one_right (by positivity) hv₁).trans
      exact mul_le_mul_of_nonneg_left hAm (sq_nonneg β)
    calc
      _ ≤ A^2+β^2*A^2 := add_le_add (one_le_pow₀ hA) hh'
      _ = _ := by ring
  have hShape : (10*v/K)^2*(2*v)/M^2 ≤ 200*r^6*A^(-(3003/1000:ℝ)) := by
    have hK2 : K^2 = A^(26/25:ℝ)*v := by
      rw [hK,mul_pow,Real.sq_sqrt hv.le,← Real.rpow_mul_natCast hA₀.le]; norm_num
    have heA : A^(76/25:ℝ) = A^2*A^(26/25:ℝ) := by
      rw [show (76/25:ℝ) = 2+26/25 by norm_num,Real.rpow_add hA₀]; norm_num
    calc
      _ ≤ (10*v/K)^2*(2*v)/(A*v/r^3)^2 := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hM' _)
      _ = 200*r^6*A^(-(76/25:ℝ)) := by
        rw [Real.rpow_neg hA₀.le,heA,div_pow,div_pow,hK2]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)
  refine ⟨hn₁,?_⟩
  have hp := sharp_price_of_ratios hr hA hM hn (by positivity : 0 ≤ 2*v)
    (by positivity : 0 ≤ 10*v/K) (sq_nonneg H) (by norm_num : (0:ℝ) ≤ 2)
    (by positivity : 0 ≤ 1+β^2) (by norm_num : (0:ℝ) ≤ 200) hCount hLog hShape
  exact hp.trans_eq (by unfold coarsePriceConstant; ring)

end
end SKSharp.UpperFlank
