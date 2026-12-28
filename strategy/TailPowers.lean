module
public import Mathlib

@[expose] public section

namespace SKSharp.TwoCopy

theorem reduceTail {p N β r : ℝ} (hn : 0 ≤ N) (hr : 0 < r) (hs : r ≤ 1/2)
    (hp : 0 ≤ p) (ht : p ≤ (N+1)*Real.exp (-(4*(16*β^2+2))*N*r^2)) :
    p^(Real.sqrt (1-r^2) / 2) ≤ (N+1)*Real.exp (-(4*(16*β^2+2))*N*r^2/4) := by
  let D := -(4*(16*β^2+2))*N*r^2
  let α := Real.sqrt (1-r^2) / 2
  have hD : D ≤ 0 := by
    dsimp only [D]
    rw [neg_mul, neg_mul, neg_nonpos]
    positivity
  have hsq : r^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hr.le hs 2
  have hα : 1/4 ≤ α := by
    have hsqrt : (1/2:ℝ) ≤ Real.sqrt (1-r^2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    unfold α
    linarith
  have hα' : α ≤ 1 := by
    have hsqrt : Real.sqrt (1-r^2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg r])
    unfold α
    linarith
  have hN : 1 ≤ N+1 := by linarith
  have he : Real.exp (D*α) ≤ Real.exp (D/4) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonpos_left hα hD]
  change p^α ≤ (N+1)*Real.exp (D/4)
  calc
    _ ≤ ((N+1)*Real.exp D)^α := Real.rpow_le_rpow hp ht (by linarith)
    _ = (N+1)^α * Real.exp (D*α) := by
      rw [Real.mul_rpow (zero_le_one.trans hN) (Real.exp_nonneg _), ← Real.exp_mul]
    _ ≤ _ := mul_le_mul (Real.rpow_le_self_of_one_le hN hα') he (Real.exp_nonneg _)
      (zero_le_one.trans hN)

theorem fieldBudget {N β r : ℝ} (_hn : 0 ≤ N) (_hr : 0 < r) :
    Real.exp (N*(1-(1-r^2))) * ((N+1)*Real.exp (-(4*(16*β^2+2))*N*r^2/4)) *
      Real.exp (16*β^2*N*(1-(1-r^2))) = (N+1)*Real.exp (-N*r^2) := by
  calc
    _ = (N+1)*(Real.exp (N*(1-(1-r^2))) * Real.exp (-(4*(16*β^2+2))*N*r^2/4) *
      Real.exp (16*β^2*N*(1-(1-r^2)))) := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

theorem combineTail {p N β r : ℝ} (hn : 0 ≤ N) (hr : 0 < r) (hs : r ≤ 1/2)
    (hp : 0 ≤ p) (ht : p ≤ (N+1)*Real.exp (-(4*(16*β^2+2))*N*r^2)) :
    Real.exp (N*(1-(1-r^2))) * p^(Real.sqrt (1-r^2) / 2) *
      Real.exp (16*β^2*N*(1-(1-r^2))) ≤ (N+1)*Real.exp (-N*r^2) := by
  rw [← fieldBudget (β := β) hn hr]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (reduceTail hn hr hs hp ht) (Real.exp_nonneg _))
    (Real.exp_nonneg _)

end SKSharp.TwoCopy
