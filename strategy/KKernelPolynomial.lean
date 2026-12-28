module
public import KConditionalTime
public import FRSB.PolynomialMomentIdentity

@[expose] public section

open Set MeasureTheory Paper FRSB MvPolynomial QuantitativeFollowup

namespace SKSharp.Scalar
noncomputable section

open scoped BigOperators

private theorem vars_X_sq (n : ℕ) : (X n ^ 2 : MomentPolynomial).vars = {n} := by
  rw [X_pow_eq_monomial,vars_monomial_single n (by norm_num) one_ne_zero]

theorem momentDrift0_M_sq : momentDrift0 (X 0 ^ 2) = X 1 ^ 2 := by
  classical
  unfold momentDrift0
  rw [vars_X_sq]
  have hp : pderiv 0 (↑(2:ℕ) : MomentPolynomial) = 0 := by
    rw [← map_natCast (MvPolynomial.C : ℝ →+* MomentPolynomial)]
    exact pderiv_C
  simp only [Finset.sum_singleton,pderiv_pow,Nat.reduceSub,pow_one,pderiv_X_self,
    mul_one,pderiv_mul,pderiv_X_self,hp,pderiv_one,zero_mul,zero_add]
  rw [← map_natCast (MvPolynomial.C : ℝ →+* MomentPolynomial)]
  calc
    _ = (MvPolynomial.C (1/2:ℝ) * MvPolynomial.C (2:ℝ)) * X 1 ^ 2 := by
      norm_num
      ring
    _ = _ := by rw [← map_mul]; norm_num

theorem momentDrift1_M_sq : momentDrift1 (X 0 ^ 2) = 0 := by
  classical
  unfold momentDrift1
  rw [vars_X_sq]
  simp

private theorem vars_M_sq_C : (X 0 ^ 2 * X 1 : MomentPolynomial).vars = {0,1} := by
  classical
  rw [X_pow_eq_monomial,X,monomial_mul_monomial,one_mul,vars_monomial one_ne_zero]
  rw [Finsupp.support_add_eq, Finsupp.support_single 0 (by norm_num : (2:ℕ) ≠ 0),
    Finsupp.support_single 1 one_ne_zero]
  · simp only [Finset.singleton_union]
  · simp

theorem eval_momentDrift0_M_sq_C (j : ℕ → ℝ) :
    eval j (momentDrift0 (X 0 ^ 2 * X 1)) = j 1 ^ 3 + 2 * j 0 * j 1 * j 2 := by
  classical
  unfold momentDrift0
  rw [vars_M_sq_C]
  have hp : ∀ k : ℕ, pderiv k (↑(2:ℕ) : MomentPolynomial) = 0 := by
    intro k
    rw [← map_natCast (MvPolynomial.C : ℝ →+* MomentPolynomial)]
    exact pderiv_C
  have hp' : ∀ k : ℕ, pderiv k (2 : MomentPolynomial) = 0 := hp
  norm_num [Finset.sum_insert,pderiv_mul,pderiv_pow,pderiv_X,hp,hp']
  ring

theorem eval_momentDrift1_M_sq_C (j : ℕ → ℝ) :
    eval j (momentDrift1 (X 0 ^ 2 * X 1)) = -(j 0 ^ 2 * j 1 ^ 2) := by
  classical
  unfold momentDrift1
  rw [vars_M_sq_C]
  norm_num [Finset.sum_insert,pderiv_mul,pderiv_pow,pderiv_X]
  ring

theorem polynomialSpatialDerivative_square (j : ℕ) :
    polynomialSpatialDerivative (X j ^ 2) = 2 * X j * X (j+1) := by
  classical
  rw [polynomialSpatialDerivative_eq,vars_X_sq]
  simp

end
end SKSharp.Scalar
