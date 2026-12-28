module
public import UShortRecoverScale

@[expose] public section

open SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def clippedTailBase (β C : ℝ) : ℝ :=
  1024000*(1+2*C)*(1+β^2)^(1/2000:ℝ)

def clippedTailRatio : ℝ := (2:ℝ)^(-(1997/2000:ℝ))

theorem clippedTailRatio_range : 0 ≤ clippedTailRatio ∧ clippedTailRatio < 1 :=
  ⟨Real.rpow_nonneg (by norm_num) _,Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)⟩

set_option maxHeartbeats 2100000 in
theorem short_shell_scale {r A v β C m : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hv : 0 < v) (hv₁ : v ≤ 1)
    (hβ : 1 ≤ β) (hC : 1 ≤ C) (hm : 0 ≤ m) (hm' : m ≤ 2*v) (k : ℕ)
    (hSize : (rankWidth r A/2)*(2:ℝ)^k ≤ v) :
    let u := (rankWidth r A/2)*(2:ℝ)^k
    let M := β^2*A*v/r^3
    let n := 1+2*(C*v)/u
    256*n/M*Real.log (1+m*u^2*M/(16*n)) ≤
      clippedTailBase β C*r^2*A^(-(1003/1000:ℝ))*clippedTailRatio^k := by
  let u := (rankWidth r A/2)*(2:ℝ)^k
  let M := β^2*A*v/r^3
  let n := 1+2*(C*v)/u
  let H := rankWidth r A
  have hA₀ := zero_lt_one.trans_le hA
  have hβ₀ := zero_lt_one.trans_le hβ
  have hC₀ := zero_lt_one.trans_le hC
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hu : 0 < u := by change 0 < (H/2)*2^k; positivity
  have hM : 0 < M := by unfold M; positivity
  have hn : 0 < n := by unfold n; positivity
  have hN : n ≤ (1+2*C)*v/u := by
    apply (le_div_iff₀ hu).mpr
    have he : n*u = u+2*(C*v) := by unfold n; field_simp
    rw [he]
    change u ≤ v at hSize
    nlinarith only [hSize]
  have hNv : v/u ≤ n := by
    have h : v/u ≤ 2*(C*v)/u := by
      apply div_le_div_of_nonneg_right _ hu.le
      linarith only [mul_le_mul_of_nonneg_right hC hv.le,mul_nonneg hC₀.le hv.le]
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  have hM' : A*v/r^3 ≤ M := by
    unfold M
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity : 0 ≤ A*v) (one_le_pow₀ hβ)
  have hCount : n/M ≤ 2*(1+2*C)*r^2*A^(-(251/250:ℝ))/(2:ℝ)^k := by
    calc
      _ ≤ ((1+2*C)*v/u)/(A*v/r^3) := div_le_div₀ (by positivity) hN (by positivity) hM'
      _ = _ := by
        unfold u rankWidth
        have hPow : A^(251/250:ℝ) = A^(1/250:ℝ)*A := by
          rw [show (251/250:ℝ) = 1/250+1 by norm_num,Real.rpow_add hA₀,Real.rpow_one]
        rw [Real.rpow_neg hA₀.le,hPow]
        field_simp
  have hArg₁ : m*u^2*M/(16*n) ≤ β^2*A^2*(2:ℝ)^(3*k) := by
    calc
      _ ≤ ((2*v)*u^2*M)/(16*(v/u)) := by
        exact div_le_div₀ (by positivity) (by gcongr) (by positivity)
          (mul_le_mul_of_nonneg_left hNv (by norm_num))
      _ = u^3*M/8 := by field_simp; ring
      _ = (β^2*v/64)*A^(253/250:ℝ)*(2:ℝ)^(3*k) := by
        unfold u M rankWidth
        have hPow : (A^(1/250:ℝ))^3*A = A^(253/250:ℝ) := by
          rw [← Real.rpow_mul_natCast hA₀.le,← Real.rpow_add_one hA₀.ne']; norm_num
        rw [mul_pow,div_pow,mul_pow,← pow_mul,Nat.mul_comm k 3]
        field_simp
        linear_combination 64*hPow
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul _ ((Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (253/250:ℝ) ≤ 2)).trans_eq (by norm_num))
          (by positivity) (sq_nonneg β)
        refine (div_le_self (by positivity) (by norm_num)).trans ?_
        exact mul_le_of_le_one_right (sq_nonneg β) hv₁
  have hArg : 1+m*u^2*M/(16*n) ≤ (1+β^2)*A^2*(2:ℝ)^(3*k) := by
    calc
      _ ≤ (A^2*(2:ℝ)^(3*k)) + β^2*A^2*(2:ℝ)^(3*k) :=
        add_le_add (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (one_le_pow₀ (by norm_num))) hArg₁
      _ = _ := by ring
  have hArg₀ : 1 ≤ 1+m*u^2*M/(16*n) := le_add_of_nonneg_right (by positivity)
  have hLog : Real.log (1+m*u^2*M/(16*n)) ≤
      2000*(1+β^2)^(1/2000:ℝ)*A^(1/1000:ℝ)*((2:ℝ)^(3/2000:ℝ))^k := by
    refine (Real.log_le_rpow_div (zero_le_one.trans hArg₀) (by norm_num : (0:ℝ)<1/2000)).trans ?_
    refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (zero_le_one.trans hArg₀) hArg (by norm_num))
      (by norm_num : (0:ℝ)≤1/2000)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (sq_nonneg A),
      ← Real.rpow_natCast A 2,← Real.rpow_mul hA₀.le,
      ← Real.rpow_natCast (2:ℝ) (3*k),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    ring_nf
  calc
    _ = 256*(n/M*Real.log (1+m*u^2*M/(16*n))) := by ring
    _ ≤ 256*((2*(1+2*C)*r^2*A^(-(251/250:ℝ))/(2:ℝ)^k)*
        (2000*(1+β^2)^(1/2000:ℝ)*A^(1/1000:ℝ)*((2:ℝ)^(3/2000:ℝ))^k)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hCount hLog (Real.log_nonneg hArg₀) (by positivity)) (by norm_num)
    _ = (clippedTailBase β C*r^2)*(A^(-(251/250:ℝ))*A^(1/1000:ℝ))*
        (((2:ℝ)^(3/2000:ℝ))^k/(2:ℝ)^k) := by unfold clippedTailBase; ring
    _ = _ := by
      have hRatio : (2:ℝ)^(3/2000:ℝ)/2 = clippedTailRatio := by
        calc
          _ = (2:ℝ)^(3/2000:ℝ)/(2:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2)]; unfold clippedTailRatio; norm_num
      rw [← Real.rpow_add hA₀,← div_pow,hRatio]
      norm_num

end
end SKSharp.UpperFlank
