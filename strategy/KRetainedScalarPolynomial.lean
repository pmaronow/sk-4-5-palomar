module
public import KIndexedRetainedScalar

@[expose] public section

open scoped Classical BigOperators

namespace SKSharp.Scalar
noncomputable section

def centeredChild (A m V U : ℝ) : ℝ := U-A*m*V

private theorem retainedScalarPolynomial_two (A m v₀ v₁ u₀ u₁ w₀ w₁ : ℝ) :
    retainedScalarPolynomial ![v₀,v₁] ![u₀,u₁] ![w₀,w₁] m (A-2*A) (A-3*A) =
      centeredChild A m v₀ u₀*centeredChild A m v₁ w₁+
        centeredChild A m v₁ u₁*centeredChild A m v₀ w₀ := by
  simp [retainedScalarPolynomial,productExcept_eq_prod_ite,productExceptTwo_eq_prod_ite,
    Fin.sum_univ_succ,Fin.prod_univ_succ,centeredChild]
  ring

private theorem retainedScalarPolynomial_three (A m v₀ v₁ v₂ u₀ u₁ u₂ : ℝ) :
    retainedScalarPolynomial ![v₀,v₁,v₂] ![u₀,u₁,u₂] ![u₀,u₁,u₂] m (A-3*A) (A-4*A) =
      2*(centeredChild A m v₀ u₀*centeredChild A m v₁ u₁*v₂+
        centeredChild A m v₀ u₀*centeredChild A m v₂ u₂*v₁+
        centeredChild A m v₁ u₁*centeredChild A m v₂ u₂*v₀) := by
  simp [retainedScalarPolynomial,productExcept_eq_prod_ite,productExceptTwo_eq_prod_ite,
    Fin.sum_univ_succ,Fin.prod_univ_succ,centeredChild]
  ring

private theorem retainedScalarPolynomial_four_same (A m V U : ℝ) :
    retainedScalarPolynomial (fun _ : Fin 4 => V) (fun _ => U) (fun _ => U) m (A-4*A) (A-5*A) =
      12*(centeredChild A m V U)^2*V^2 := by
  simp [retainedScalarPolynomial,productExcept_eq_prod_ite,productExceptTwo_eq_prod_ite,
    Fin.sum_univ_succ,Fin.prod_univ_succ,centeredChild]
  ring

theorem retainedScalarPolynomial_binary (A m : ℝ) (V U W : Fin 2 → ℝ) :
    retainedScalarPolynomial V U W m (A-2*A) (A-3*A) =
      centeredChild A m (V 0) (U 0)*centeredChild A m (V 1) (W 1)+
        centeredChild A m (V 1) (U 1)*centeredChild A m (V 0) (W 0) := by
  have hVec (f : Fin 2 → ℝ) : ![f 0,f 1] = f := by funext j; fin_cases j <;> rfl
  simpa only [hVec] using retainedScalarPolynomial_two A m (V 0) (V 1) (U 0) (U 1) (W 0) (W 1)

theorem retainedScalarPolynomial_ternary (A m : ℝ) (V U W : Fin 3 → ℝ) (h : U=W) :
    retainedScalarPolynomial V U W m (A-3*A) (A-4*A) =
      2*(centeredChild A m (V 0) (U 0)*centeredChild A m (V 1) (U 1)*V 2+
        centeredChild A m (V 0) (U 0)*centeredChild A m (V 2) (U 2)*V 1+
        centeredChild A m (V 1) (U 1)*centeredChild A m (V 2) (U 2)*V 0) := by
  subst W
  have hVec (f : Fin 3 → ℝ) : ![f 0,f 1,f 2] = f := by funext j; fin_cases j <;> rfl
  simpa only [hVec] using retainedScalarPolynomial_three A m (V 0) (V 1) (V 2) (U 0) (U 1) (U 2)

theorem retainedScalarPolynomial_quaternary_of_const (A m : ℝ) (V U W : Fin 4 → ℝ)
    (v u : ℝ) (hV : ∀ i, V i = v) (hU : ∀ i, U i = u) (hW : ∀ i, W i = u) :
    retainedScalarPolynomial V U W m (A-4*A) (A-5*A) = 12*(centeredChild A m v u)^2*v^2 := by
  rw [funext hV,funext hU,funext hW]
  exact retainedScalarPolynomial_four_same A m v u

end
end SKSharp.Scalar
