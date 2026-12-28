module
public import SKUpper.Marked.ContinuationGraft

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace SKUpper

theorem integral_twoContinuation_overlap {A I : Type} [Finite A] [Fintype I]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Measure A) [IsProbabilityMeasure P] (u : A → I → ℝ) :
    (∫ z : A × A, ∑ i, u z.1 i * u z.2 i ∂P.prod P) =
      ∑ i, (∫ a, u a i ∂P)^2 := by
  rw [integral_finsetSum _ (fun i _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [pow_two] using
    (integral_prod_mul (μ := P) (ν := P) (fun a => u a i) (fun a => u a i))

theorem integral_unusedPair_centered {X A I : Type} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] [Fintype I]
    (P : Measure X) [SFinite P] (κ : Kernel X A) [IsMarkovKernel κ]
    (u : A → I → ℝ) (D : X → ℝ) :
    let F := fun z : X × (A × A) =>
      D z.1 * ((∑ i, u z.2.1 i * u z.2.2 i) - ∑ i, (∫ a, u a i ∂κ z.1)^2)
    Integrable F (P ⊗ₘ (κ ×ₖ κ)) →
      (∫ z, F z ∂(P ⊗ₘ (κ ×ₖ κ))) = 0 := by
  dsimp only
  intro hF
  rw [Measure.integral_compProd hF]
  have hz (x : X) :
      (∫ z : A × A, D x * ((∑ i, u z.1 i * u z.2 i) -
        ∑ i, (∫ a, u a i ∂κ x)^2) ∂(κ ×ₖ κ) x) = 0 := by
    rw [Kernel.prod_apply, integral_const_mul,
      integral_sub Integrable.of_finite (integrable_const _), integral_twoContinuation_overlap,
      integral_const]
    simp
  simp only [hz, integral_zero]

end SKUpper
