module
public import UFarPowers

@[expose] public section

namespace SKSharp
noncomputable section

private theorem nearMonomial_bound {A Z X a z x : ℝ} (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hX : 1 ≤ X)
    (ha : a ≤ -(3/2000:ℝ)) (hz : z ≤ -(1/9:ℝ)) (hx : x ≤ 2/9) :
    A^a*Z^z*X^x ≤ A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))*X^(2/9:ℝ) := by
  exact mul_le_mul
    (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hA ha)
      (Real.rpow_le_rpow_of_exponent_le hZ hz) (by positivity) (by positivity))
    (Real.rpow_le_rpow_of_exponent_le hX hx) (by positivity) (by positivity)

private theorem pow_add_three_le {x y z h : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    (x+y+z)^h ≤ x^h+y^h+z^h :=
  (Real.rpow_add_le_add_rpow (add_nonneg hx hy) hz hh hh1).trans
    (add_le_add (Real.rpow_add_le_add_rpow hx hy hh hh1) le_rfl)

private theorem nearFeedbackPower {X : ℝ} (hX : 0 ≤ X) :
    (max 1 X)^(2/9:ℝ) ≤ 1 + X^(2/9:ℝ) := by
  rcases le_total X 1 with h | h
  · rw [max_eq_left h,Real.one_rpow]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hX _)
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left zero_le_one

theorem nearCurvatureMeanPower {A Z X F e : ℝ} (hA : 1 ≤ A) (hZ : 1 ≤ Z)
    (hX : 0 ≤ X) (hF : 1 ≤ F) (he : 0 ≤ e)
    (hPrice : e ≤ F*(A^(-(7/1000:ℝ)) + A^(-(1/50:ℝ))*Z*X + A^(-(10:ℝ))*Z^2)) :
    A^(1/3-49/100:ℝ)*Z^(-(1/2:ℝ))*e^(1/6:ℝ) ≤
      3*F*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))*(1+X^(2/9:ℝ)) := by
  have hA₀ := zero_lt_one.trans_le hA
  have hZ₀ := zero_lt_one.trans_le hZ
  have hF₀ := zero_le_one.trans hF
  let Y := max 1 X
  have hY : 1 ≤ Y := le_max_left ..
  have hY₀ := zero_lt_one.trans_le hY
  let a := A^(-(7/1000:ℝ))
  let b := A^(-(1/50:ℝ))*Z*Y
  let c := A^(-(10:ℝ))*Z^2
  let D := A^(1/3-49/100:ℝ)*Z^(-(1/2:ℝ))
  let B := A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))*Y^(2/9:ℝ)
  have hp : e ≤ F*(a+b+c) := hPrice.trans (by
    apply mul_le_mul_of_nonneg_left _ hF₀
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right 1 X)
      (by positivity))) le_rfl)
  have he' := Real.rpow_le_rpow he hp (by norm_num : (0:ℝ) ≤ 1/6)
  have ha : D*a^(1/6:ℝ) ≤ B := by
    calc
      _ = A^(1/3-49/100+(-(7/1000))*(1/6):ℝ)*Z^(-(1/2:ℝ))*Y^(0:ℝ) := by
        dsimp [D,a]
        rw [← Real.rpow_mul hA₀.le,Real.rpow_add hA₀,Real.rpow_zero]
        ring
      _ ≤ _ := nearMonomial_bound hA hZ hY (by norm_num) (by norm_num) (by norm_num)
  have hb : D*b^(1/6:ℝ) ≤ B := by
    calc
      _ = A^(1/3-49/100+(-(1/50))*(1/6):ℝ)*Z^(-(1/2)+1/6:ℝ)*Y^(1/6:ℝ) := by
        dsimp [D,b]
        rw [Real.mul_rpow (by positivity : 0 ≤ A^(-(1/50:ℝ))*Z) hY₀.le,
          Real.mul_rpow (by positivity : 0 ≤ A^(-(1/50:ℝ))) hZ₀.le,
          ← Real.rpow_mul hA₀.le,Real.rpow_add hA₀,Real.rpow_add hZ₀]
        ring
      _ ≤ _ := nearMonomial_bound hA hZ hY (by norm_num) (by norm_num) (by norm_num)
  have hc : D*c^(1/6:ℝ) ≤ B := by
    calc
      _ = A^(1/3-49/100+(-(10))*(1/6):ℝ)*Z^(-(1/2)+2*(1/6):ℝ)*Y^(0:ℝ) := by
        dsimp [D,c]
        rw [Real.mul_rpow (by positivity : 0 ≤ A^(-(10:ℝ))) (sq_nonneg Z),
          ← Real.rpow_mul hA₀.le, ← Real.rpow_natCast, ← Real.rpow_mul hZ₀.le,
          Real.rpow_add hA₀,Real.rpow_add hZ₀,Real.rpow_zero]
        norm_num
        ring
      _ ≤ _ := nearMonomial_bound hA hZ hY (by norm_num) (by norm_num) (by norm_num)
  have hsum := pow_add_three_le (show 0 ≤ a by dsimp [a]; positivity)
    (show 0 ≤ b by dsimp [b]; positivity) (show 0 ≤ c by dsimp [c]; positivity)
    (by norm_num : (0:ℝ) ≤ 1/6) (by norm_num)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ D*(F*(a+b+c))^(1/6:ℝ) := mul_le_mul_of_nonneg_left he' hD
    _ = F^(1/6:ℝ)*(D*(a+b+c)^(1/6:ℝ)) := by
      rw [Real.mul_rpow hF₀ (by dsimp [a,b,c]; positivity)]
      ring
    _ ≤ F^(1/6:ℝ)*(D*a^(1/6:ℝ)+D*b^(1/6:ℝ)+D*c^(1/6:ℝ)) := by
      rw [← mul_add D,← mul_add D]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hD) (Real.rpow_nonneg hF₀ _)
    _ ≤ F*(B+B+B) := mul_le_mul (Real.rpow_le_self_of_one_le hF (by norm_num))
      (add_le_add (add_le_add ha hb) hc) (by positivity) hF₀
    _ = 3*F*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))*Y^(2/9:ℝ) := by dsimp [B]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (nearFeedbackPower hX) (by positivity)

theorem nearHeightMeanPower {A Z Z₀ X F e c : ℝ} (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hZ₀ : 1 ≤ Z₀)
    (hX : 0 ≤ X) (hF : 1 ≤ F) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hEarly : Z ≤ Z₀ ∧ c ≤ A^(-(10:ℝ))*Z^2 ∨ c = 0)
    (hPrice : e ≤ F*(A^(-(7/1000:ℝ)) + A^(-(1/50:ℝ))*Z*X + c)) :
    Z^(-(4/9:ℝ))*Z₀^(-(1/9:ℝ))*e^(2/9:ℝ) ≤
      3*F*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))*(1+X^(2/9:ℝ)) := by
  have hA₀ := zero_lt_one.trans_le hA
  have hZ₀' := zero_lt_one.trans_le hZ
  have hF₀ := zero_le_one.trans hF
  let Y := max 1 X
  have hY : 1 ≤ Y := le_max_left ..
  have hY₀ := zero_lt_one.trans_le hY
  let a := A^(-(7/1000:ℝ))
  let b := A^(-(1/50:ℝ))*Z*Y
  let D := Z^(-(4/9:ℝ))*Z₀^(-(1/9:ℝ))
  let B := A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))*Y^(2/9:ℝ)
  have hZ₀pow : Z₀^(-(1/9:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hZ₀ (by norm_num)
  have hp : e ≤ F*(a+b+c) := hPrice.trans (by
    apply mul_le_mul_of_nonneg_left _ hF₀
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right 1 X)
      (by positivity))) le_rfl)
  have he' := Real.rpow_le_rpow he hp (by norm_num : (0:ℝ) ≤ 2/9)
  have ha : D*a^(2/9:ℝ) ≤ B := by
    calc
      _ ≤ Z^(-(4/9:ℝ))*1*a^(2/9:ℝ) := by dsimp [D]; gcongr
      _ = A^((-(7/1000))*(2/9):ℝ)*Z^(-(4/9:ℝ))*Y^(0:ℝ) := by
        dsimp [a]
        rw [← Real.rpow_mul hA₀.le,Real.rpow_zero]
        ring
      _ ≤ _ := nearMonomial_bound hA hZ hY (by norm_num) (by norm_num) (by norm_num)
  have hb : D*b^(2/9:ℝ) ≤ B := by
    calc
      _ ≤ Z^(-(4/9:ℝ))*1*b^(2/9:ℝ) := by dsimp [D]; gcongr
      _ = A^((-(1/50))*(2/9):ℝ)*Z^(-(4/9)+2/9:ℝ)*Y^(2/9:ℝ) := by
        dsimp [b]
        rw [Real.mul_rpow (by positivity : 0 ≤ A^(-(1/50:ℝ))*Z) hY₀.le,
          Real.mul_rpow (by positivity : 0 ≤ A^(-(1/50:ℝ))) hZ₀'.le,
          ← Real.rpow_mul hA₀.le,Real.rpow_add hZ₀']
        ring
      _ ≤ _ := nearMonomial_bound hA hZ hY (by norm_num) (by norm_num) (by norm_num)
  have hc' : D*c^(2/9:ℝ) ≤ B := by
    rcases hEarly with ⟨h₀,hcPrice⟩ | hc₀
    · have hZ' := Real.rpow_le_rpow_of_nonpos hZ₀' h₀ (by norm_num : -(1/9:ℝ) ≤ 0)
      have hc'' := Real.rpow_le_rpow hc hcPrice (by norm_num : (0:ℝ) ≤ 2/9)
      calc
        _ ≤ Z^(-(4/9:ℝ))*Z^(-(1/9:ℝ))*(A^(-(10:ℝ))*Z^2)^(2/9:ℝ) := by
          dsimp [D]
          gcongr
        _ = A^((-(10))*(2/9):ℝ)*Z^(-(4/9)+(-(1/9))+2*(2/9):ℝ)*Y^(0:ℝ) := by
          rw [Real.mul_rpow (by positivity : 0 ≤ A^(-(10:ℝ))) (sq_nonneg Z),
            ← Real.rpow_mul hA₀.le, ← Real.rpow_natCast, ← Real.rpow_mul hZ₀'.le,
            Real.rpow_add hZ₀',Real.rpow_add hZ₀',Real.rpow_zero]
          norm_num
          ring
        _ ≤ _ := nearMonomial_bound hA hZ hY (by norm_num) (by norm_num) (by norm_num)
    · rw [hc₀,Real.zero_rpow (by norm_num : (2/9:ℝ) ≠ 0),mul_zero]
      dsimp [B]
      positivity
  have hsum := pow_add_three_le (show 0 ≤ a by dsimp [a]; positivity)
    (show 0 ≤ b by dsimp [b]; positivity) hc
    (by norm_num : (0:ℝ) ≤ 2/9) (by norm_num)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ D*(F*(a+b+c))^(2/9:ℝ) := mul_le_mul_of_nonneg_left he' hD
    _ = F^(2/9:ℝ)*(D*(a+b+c)^(2/9:ℝ)) := by
      rw [Real.mul_rpow hF₀ (add_nonneg (add_nonneg (by dsimp [a]; positivity)
        (by dsimp [b]; positivity)) hc)]
      ring
    _ ≤ F^(2/9:ℝ)*(D*a^(2/9:ℝ)+D*b^(2/9:ℝ)+D*c^(2/9:ℝ)) := by
      rw [← mul_add D,← mul_add D]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hD) (Real.rpow_nonneg hF₀ _)
    _ ≤ F*(B+B+B) := mul_le_mul (Real.rpow_le_self_of_one_le hF (by norm_num))
      (add_le_add (add_le_add ha hb) hc') (by positivity) hF₀
    _ = 3*F*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))*Y^(2/9:ℝ) := by dsimp [B]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (nearFeedbackPower hX) (by positivity)

end
end SKSharp
