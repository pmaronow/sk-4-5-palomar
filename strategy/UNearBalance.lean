module
public import UNearPowers
import all UFarPowers
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace SKSharp
noncomputable section

open private powerProduct powerProduct_pos powerProduct_mul powerProduct_rpow from UFarPowers

theorem nearVariance_absorb {R W X : ℝ} (hR : 0 ≤ R) (hW : 0 ≤ W) (hX : 0 ≤ X)
    (h : X ≤ R + W*(1+X^(2/9:ℝ))) :
    X ≤ 2*(R+W) + (2*W)^(9/7:ℝ) := by
  by_cases hSmall : X ≤ 2*(R+W)
  · exact hSmall.trans (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))
  have hX₀ : 0 < X := (by positivity : 0 ≤ 2*(R+W)).trans_lt (lt_of_not_ge hSmall)
  have hi : X/2 ≤ W*X^(2/9:ℝ) := by nlinarith only [h,lt_of_not_ge hSmall]
  have hPow : X^(7/9:ℝ) ≤ 2*W := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hX₀ (2/9:ℝ))
    rw [← Real.rpow_add hX₀,show (7/9:ℝ)+2/9 = 1 by norm_num,Real.rpow_one]
    linarith only [hi]
  calc
    X = (X^(7/9:ℝ))^(9/7:ℝ) := by rw [← Real.rpow_mul hX₀.le]; norm_num
    _ ≤ (2*W)^(9/7:ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hX _) hPow (by norm_num)
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem nearScale_identity {r A : ℝ} (hr : 0 < r) (hA : 0 < A) :
    (r^(-(3:ℝ))*A)^(-(2/3:ℝ)) = r^2*A^(-(2/3:ℝ)) := by
  rw [Real.mul_rpow (by positivity) hA.le,← Real.rpow_mul hr.le]
  norm_num

theorem nearCurvaturePhysicalLedger {r A Z X F e K M v : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hZ : 1 ≤ Z) (hX : 0 ≤ X) (hF : 1 ≤ F) (he : 0 ≤ e) (hK : 0 ≤ K)
    (hM : r^(-(3:ℝ))*A ≤ M) (hv : 0 ≤ v) (hv₁ : v ≤ 1)
    (hKprice : K ≤ F*M^(-(2/3:ℝ)))
    (hPrice : e/r^3 ≤ F*(A^(-(7/1000:ℝ)) + A^(-(1/50:ℝ))*Z*X + A^(-(10:ℝ))*Z^2)) :
    let b := r*A^(49/50:ℝ)*Z
    (r^2*A)*((M*b)⁻¹ + M^(-(2/3:ℝ)) *
      (v^(1/6:ℝ)*e^(1/6:ℝ)/Real.sqrt b + K^(1/3:ℝ)*b^(-(2/3:ℝ)))) ≤
        5*F*r^4*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))*(1+X^(2/9:ℝ)) := by
  let b := r*A^(49/50:ℝ)*Z
  let a := r^(-(3:ℝ))*A
  let ρ := r^2*A
  let R := r^4*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))
  let W := 1+X^(2/9:ℝ)
  have hA₀ := zero_lt_one.trans_le hA
  have hZ₀ := zero_lt_one.trans_le hZ
  have hF₀ := zero_lt_one.trans_le hF
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hB₀ : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have haM : a ≤ M := hM
  have hM₀ := ha.trans_le hM
  have hW₁ : 1 ≤ W := le_add_of_nonneg_right (Real.rpow_nonneg hX _)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hLimit (s t : ℝ) (hs : s ≤ -(3/2000:ℝ)) (ht : t ≤ -(1/9:ℝ)) :
      r^4*A^s*Z^t ≤ R :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA hs) (pow_nonneg hr.le _))
      (Real.rpow_le_rpow_of_exponent_le hZ ht) (by positivity) (by positivity)
  have hOne : ρ*(M*b)⁻¹ ≤ R := by
    calc
      _ ≤ ρ*(a*b)⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (mul_pos ha hB₀) (mul_le_mul_of_nonneg_right haM hB₀.le)) hρ
      _ = r^4*A^(-(49/50:ℝ))*Z^(-1:ℝ) := by
        dsimp only [ρ,a,b]
        rw [Real.rpow_neg hr.le, Real.rpow_neg hA₀.le]
        have hCubePower : r^(3:ℝ) = r^(3:ℕ) := by norm_num
        rw [hCubePower,Real.rpow_neg_one]
        have hA₁ : A^(49/50:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA₀ _).ne'
        field_simp
      _ ≤ _ := hLimit _ _ (by norm_num) (by norm_num)
  have hMprev := Real.rpow_le_rpow_of_nonpos ha haM (by norm_num : -(2/3:ℝ) ≤ 0)
  have hV : v^(1/6:ℝ) ≤ 1 := Real.rpow_le_one hv hv₁ (by norm_num)
  have hE := nearCurvatureMeanPower hA hZ hX hF (div_nonneg he (by positivity)) hPrice
  have hFactor : ρ*a^(-(2/3:ℝ))*(e^(1/6:ℝ)/Real.sqrt b) =
      r^4*(A^(1/3-49/100:ℝ)*Z^(-(1/2:ℝ))*(e/r^3)^(1/6:ℝ)) := by
    dsimp only [ρ,a,b]
    rw [nearScale_identity hr hA₀,Real.sqrt_eq_rpow,Real.div_rpow he (by positivity : 0 ≤ r^3),
      Real.mul_rpow (by positivity : 0 ≤ r*A^(49/50:ℝ)) hZ₀.le,
      Real.mul_rpow hr.le (by positivity : 0 ≤ A^(49/50:ℝ)),
      ← Real.rpow_mul hA₀.le]
    have hCube : (r^3)^(1/6:ℝ) = r^(1/2:ℝ) := by
      rw [← Real.rpow_natCast r 3,← Real.rpow_mul hr.le]
      norm_num
    rw [hCube,Real.rpow_neg hZ₀.le,show (1/3-49/100:ℝ) = 1+(-(2/3))+(-(49/50*(1/2))) by norm_num]
    rw [Real.rpow_add hA₀,Real.rpow_add hA₀,Real.rpow_one,Real.rpow_neg hA₀.le]
    norm_num
    field_simp
    have hAinv : A^(49/100:ℝ)*A^(-(49/100:ℝ)) = 1 := by
      rw [←Real.rpow_add hA₀]
      norm_num
    linear_combination -e^(1/6:ℝ)*hAinv
  have hMean : ρ*M^(-(2/3:ℝ))*(v^(1/6:ℝ)*e^(1/6:ℝ)/Real.sqrt b) ≤ 3*F*R*W := by
    calc
      _ ≤ ρ*a^(-(2/3:ℝ))*(e^(1/6:ℝ)/Real.sqrt b) := by
        gcongr
        exact (mul_le_of_le_one_left (Real.rpow_nonneg he _) hV)
      _ = _ := hFactor
      _ ≤ _ := (mul_le_mul_of_nonneg_left hE (pow_nonneg hr.le _)).trans_eq (by dsimp [R,W]; ring)
  let Q := powerProduct F r A 1
  have hQpos := powerProduct_pos hF₀ hr hA₀ zero_lt_one
  have hp := powerProduct_rpow hF₀ hr hA₀ zero_lt_one
  have hm := powerProduct_mul hF₀ hr hA₀ zero_lt_one
  have hρQ : ρ = Q 0 2 1 0 := by simp [ρ,Q,powerProduct]
  have haQ : a = Q 0 (-3) 1 0 := by simp [a,Q,powerProduct]
  have hFQ : F = Q 1 0 0 0 := by simp [Q,powerProduct]
  have hbQ : b = Q 0 1 (49/50) 0*Z := by simp [b,Q,powerProduct]
  have hK' : K ≤ F*a^(-(2/3:ℝ)) := hKprice.trans (mul_le_mul_of_nonneg_left hMprev hF₀.le)
  have hPrim : ρ*M^(-(2/3:ℝ))*(K^(1/3:ℝ)*b^(-(2/3:ℝ))) ≤ F*R := by
    calc
      _ ≤ ρ*a^(-(2/3:ℝ))*((F*a^(-(2/3:ℝ)))^(1/3:ℝ)*b^(-(2/3:ℝ))) := by
        gcongr
      _ = (ρ*a^(-(2/3:ℝ))*(F*a^(-(2/3:ℝ)))^(1/3:ℝ)*
          (Q 0 1 (49/50) 0)^(-(2/3:ℝ)))*Z^(-(2/3:ℝ)) := by
        rw [hbQ,Real.mul_rpow (hQpos _ _ _ _).le hZ₀.le]
        ring
      _ = Q (1/3) 4 (-(122/225)) 0 * Z^(-(2/3:ℝ)) := by
        rw [hρQ,haQ,hFQ]
        simp only [Q,hp,hm]
        norm_num
      _ = F^(1/3:ℝ)*(r^4*A^(-(122/225:ℝ))*Z^(-(2/3:ℝ))) := by
        simp only [Q,powerProduct,Real.one_rpow,mul_one]
        norm_num
        ring
      _ ≤ _ := mul_le_mul (Real.rpow_le_self_of_one_le hF (by norm_num))
        (hLimit _ _ (by norm_num) (by norm_num)) (by positivity) hF₀.le
  have hTot : R+3*F*R*W+F*R ≤ 5*F*R*W := by
    have hRW := le_mul_of_one_le_right hR hW₁
    have hFRW := mul_le_mul_of_nonneg_left hRW hF₀.le
    have hFR := le_mul_of_one_le_left hR hF
    linarith only [hFR,hFRW]
  dsimp only
  calc
    _ ≤ R+3*F*R*W+F*R := by
      linear_combination hOne+hMean+hPrim
    _ ≤ _ := hTot.trans_eq (by dsimp [R,W]; ring)

end
end SKSharp
