module
public import UNearBalance
import all UFarPowers
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace SKSharp
noncomputable section

open private powerProduct powerProduct_pos powerProduct_mul powerProduct_rpow from UFarPowers

theorem nearHeightPhysicalLedger {r A Z X F e K M v : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hX : 0 ≤ X) (hF : 1 ≤ F)
    (he : 0 ≤ e) (hK : 0 ≤ K) (hM : r^(-(3:ℝ))*A ≤ M)
    (hv : A^(-(501/500:ℝ)) ≤ v)
    (hPrimitive : K ≤ F*M^(-(2/3:ℝ)))
    (hError : e/r^3 ≤ F*(A^(-(7/1000:ℝ)) + A^(-(1/50:ℝ))*Z*X + A^(-(10:ℝ))*Z^2)) :
    let ρ := r^2*A
    let H := r*A^(49/50:ℝ)*Z/2
    let ξ := ρ*Z^2
    ρ*((1+v/Real.sqrt ξ+v/H)/(M*v)+M^(-(2/3:ℝ))*
      (ξ^(-(1/3:ℝ))*e^(2/9:ℝ)+v^(-(1/3:ℝ))*(K/ξ)^(2/3:ℝ))) ≤
      r^5/v+7*F*r^4*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))*(1+X^(2/9:ℝ)) := by
  let Q := powerProduct F r A Z
  let a := r^(-(3:ℝ))*A
  let ρ := r^2*A
  let H := r*A^(49/50:ℝ)*Z/2
  let ξ := ρ*Z^2
  let R := r^4*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))
  let W := 1+X^(2/9:ℝ)
  have hA₀ := zero_lt_one.trans_le hA
  have hZ₀ := zero_lt_one.trans_le hZ
  have hF₀ := zero_lt_one.trans_le hF
  have hQa := powerProduct_pos hF₀ hr hA₀ hZ₀
  have hp := powerProduct_rpow hF₀ hr hA₀ hZ₀
  have hm := powerProduct_mul hF₀ hr hA₀ hZ₀
  have ha : 0 < a := by dsimp [a]; positivity
  have hM₀ := ha.trans_le hM
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hW : 1 ≤ W := le_add_of_nonneg_right (Real.rpow_nonneg hX _)
  have hFQ : F = Q 1 0 0 0 := by simp [Q,powerProduct]
  have hρQ : ρ = Q 0 2 1 0 := by simp [ρ,Q,powerProduct]
  have haQ : a = Q 0 (-3) 1 0 := by simp [a,Q,powerProduct]
  have hHQ : H = Q 0 1 (49/50) 1/2 := by simp [H,Q,powerProduct]
  have hξQ : ξ = Q 0 2 1 2 := by simp [ξ,ρ,Q,powerProduct]
  have hvQ : A^(-(501/500:ℝ)) = Q 0 0 (-(501/500)) 0 := by simp [Q,powerProduct]
  have hRBound (u t : ℝ) (hu : u ≤ -(3/2000:ℝ)) (ht : t ≤ -(1/9:ℝ)) :
      r^4*A^u*Z^t ≤ R :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA hu) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hZ ht) (by positivity) (by positivity)
  have hCount : ρ*((1+v/Real.sqrt ξ+v/H)/(M*v)) ≤ r^5/v+3*R := by
    have hUnit : ρ/a = r^5 := by
      dsimp [ρ,a]
      rw [Real.rpow_neg hr.le,show r^(3:ℝ) = r^3 by norm_num]
      field_simp
    have hSqrt : (ρ/a)/(Real.sqrt ξ) ≤ R := by
      calc
        _ = Q 0 4 (-1/2) (-1) := by
          rw [div_eq_mul_inv,div_eq_mul_inv,← Real.rpow_neg_one a,
            ← Real.rpow_neg_one (Real.sqrt ξ),Real.sqrt_eq_rpow,hρQ,haQ,hξQ]
          simp only [Q,hp,hm]
          norm_num
        _ ≤ _ := by
          simp only [Q,powerProduct,Real.rpow_zero,one_mul]
          rw [show r^(4:ℝ)=r^4 by norm_num]
          exact hRBound _ _ (by norm_num) (by norm_num)
    have hHeight : (ρ/a)/H ≤ 2*R := by
      calc
        _ = 2*Q 0 4 (-(49/50)) (-1) := by
          rw [hHQ, div_div_eq_mul_div,div_eq_mul_inv,div_eq_mul_inv,← Real.rpow_neg_one a,
            ← Real.rpow_neg_one (Q 0 1 (49/50) 1),hρQ,haQ]
          have heq : Q 0 2 1 0 * (Q 0 (-3) 1 0)^(-1:ℝ)*2*(Q 0 1 (49/50) 1)^(-1:ℝ) =
              2*(Q 0 2 1 0 * (Q 0 (-3) 1 0)^(-1:ℝ)*(Q 0 1 (49/50) 1)^(-1:ℝ)) := by ring
          rw [heq]
          simp only [Q,hp,hm]
          norm_num
        _ ≤ _ := by
          simp only [Q,powerProduct,Real.rpow_zero,one_mul]
          rw [show r^(4:ℝ)=r^4 by norm_num]
          exact mul_le_mul_of_nonneg_left (hRBound _ _ (by norm_num) (by norm_num)) (by norm_num)
    calc
      _ ≤ ρ*((1+v/Real.sqrt ξ+v/H)/(a*v)) := by gcongr
      _ = (ρ/a)/v+(ρ/a)/Real.sqrt ξ+(ρ/a)/H := by
        field_simp [ha.ne',hH.ne',hv₀.ne',(Real.sqrt_pos.2 hξ).ne']
      _ ≤ _ := by rw [← hUnit]; linarith only [hSqrt,hHeight]
  have hM' := Real.rpow_le_rpow_of_nonpos ha hM (by norm_num : -(2/3:ℝ) ≤ 0)
  have hK' : K ≤ F*a^(-(2/3:ℝ)) := hPrimitive.trans (mul_le_mul_of_nonneg_left hM' hF₀.le)
  have hE := nearHeightMeanPower hA hZ hZ hX hF
    (div_nonneg he (by positivity)) (by positivity : 0 ≤ A^(-(10:ℝ))*Z^2)
    (Or.inl ⟨le_rfl,le_rfl⟩) hError
  have hMean : ρ*M^(-(2/3:ℝ))*(ξ^(-(1/3:ℝ))*e^(2/9:ℝ)) ≤ 3*F*R*W := by
    calc
      _ ≤ ρ*a^(-(2/3:ℝ))*(ξ^(-(1/3:ℝ))*e^(2/9:ℝ)) := by gcongr
      _ = (ρ*a^(-(2/3:ℝ))*ξ^(-(1/3:ℝ))*(r^3)^(2/9:ℝ))*(e/r^3)^(2/9:ℝ) := by
        have hFactor : (r^3)^(2/9:ℝ)*(e/r^3)^(2/9:ℝ) = e^(2/9:ℝ) := by
          rw [← Real.mul_rpow (by positivity : 0 ≤ r^3) (div_nonneg he (by positivity))]
          congr 1
          field_simp
        linear_combination - (ρ*a^(-(2/3:ℝ))*ξ^(-(1/3:ℝ))) * hFactor
      _ = r^4*(Z^(-(2/3:ℝ))*(e/r^3)^(2/9:ℝ)) := by
        have heq : ρ*a^(-(2/3:ℝ))*ξ^(-(1/3:ℝ))*
            (r^3)^(2/9:ℝ) = r^4*Z^(-(2/3:ℝ)) := by
          have hR3 : r^3 = Q 0 3 0 0 := by simp [Q,powerProduct]
          rw [hρQ,haQ,hξQ,hR3]
          have hQ : Q 0 2 1 0*(Q 0 (-3) 1 0)^(-(2/3:ℝ))*(Q 0 2 1 2)^(-(1/3:ℝ))*
              (Q 0 3 0 0)^(2/9:ℝ) = Q 0 4 0 (-(2/3)) := by
            simp only [Q,hp,hm]
            norm_num
          rw [hQ]
          simp [Q,powerProduct]
        rw [heq]
        ring
      _ ≤ r^4*((Z^(-(4/9:ℝ))*Z^(-(1/9:ℝ)))*(e/r^3)^(2/9:ℝ)) := by
        rw [← Real.rpow_add hZ₀]
        gcongr
        norm_num
      _ ≤ _ := (mul_le_mul_of_nonneg_left hE (pow_nonneg hr.le _)).trans_eq
        (by dsimp [R,W]; ring)
  have hPrimitivePay : ρ*M^(-(2/3:ℝ))*(v^(-(1/3:ℝ))*(K/ξ)^(2/3:ℝ)) ≤ F*R := by
    calc
      _ ≤ ρ*a^(-(2/3:ℝ))*
          ((A^(-(501/500:ℝ)))^(-(1/3:ℝ))*(F*a^(-(2/3:ℝ))/ξ)^(2/3:ℝ)) := by
        have hvM := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hA₀ _) hv
          (by norm_num : -(1/3:ℝ) ≤ 0)
        gcongr
      _ = Q (2/3) 4 (-(1997/4500)) (-(4/3)) := by
        rw [show F*a^(-(2/3:ℝ))/ξ = F*a^(-(2/3:ℝ))*ξ⁻¹ from div_eq_mul_inv _ _,
          ← Real.rpow_neg_one ξ,hρQ,haQ,hξQ,hvQ,hFQ]
        simp only [Q,hp,hm]
        norm_num
      _ = F^(2/3:ℝ)*(r^4*A^(-(1997/4500:ℝ))*Z^(-(4/3:ℝ))) := by
        simp only [Q,powerProduct]
        rw [show r^(4:ℝ)=r^4 by norm_num]
        ring
      _ ≤ _ := mul_le_mul (Real.rpow_le_self_of_one_le hF (by norm_num))
        (hRBound _ _ (by norm_num) (by norm_num)) (by positivity) hF₀.le
  have hSum : 3*R+3*F*R*W+F*R ≤ 7*F*R*W := by
    have hRW := le_mul_of_one_le_right hR hW
    have hFRW := mul_le_mul_of_nonneg_left hRW hF₀.le
    have hFR := le_mul_of_one_le_left hR hF
    linarith only [hFRW,hFR]
  dsimp only
  calc
    _ ≤ r^5/v+3*R+3*F*R*W+F*R := by linear_combination hCount+hMean+hPrimitivePay
    _ ≤ _ := by
      dsimp [R,W] at hSum
      linarith only [hSum]

end
end SKSharp
