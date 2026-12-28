module
public import SX.Expand.Statements.PhysicalProduct

namespace SKSharp.Expand.Proofs

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.Spine UpperFlank

private theorem fiber_integral {α β : Type} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [Fintype β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (π : α → β) (f : β → ℝ) :
    ∫ y, f (π y) ∂μ = ∑ v, μ.real {y | π y = v} * f v := by
  have hπ : Measurable π := measurable_of_finite π
  have hf : Measurable f := measurable_of_finite f
  have h1 : ∫ y, f (π y) ∂μ = ∫ v, f v ∂(μ.map π) :=
    (integral_map hπ.aemeasurable hf.aestronglyMeasurable).symm
  have hint : Integrable f (μ.map π) := Integrable.of_finite
  rw [h1, integral_fintype hint]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hs : π ⁻¹' {v} = {y | π y = v} := rfl
  rw [smul_eq_mul, measureReal_def, measureReal_def,
    Measure.map_apply hπ (measurableSet_singleton v), hs]

public theorem PhysicalSideSum : SKSharp.ExpPhysSideSumStatement := by
  intro D j x G hG ω
  dsimp only
  unfold jointSideAverage
  dsimp only
  have hsing := CompactShape.forestOutcomeSingleton (S := Configuration D.N)
    (comb (jointPast x.1)).sideShape
  have hmk : IsMarkovKernel ((comb (jointPast x.1)).trialSideKernel D) :=
    (comb (jointPast x.1)).trialSideKernel_markov D
  have hpt : ∀ y : SideOutcome D.N (comb (jointPast x.1)),
      G (fun o => readSideName D (comb (jointPast x.1)) y (.inl o)) =
        G (expPhysFill D (expPhysProject D x y)) := by
    intro y
    refine hG _ _ fun o ho1 ho2 => ?_
    rcases o with ⟨_ | i, _ | _⟩
    · exact absurd rfl ho1
    · exact absurd rfl ho2
    · rfl
    · rfl
  calc ∫ y, G (fun o => readSideName D (comb (jointPast x.1)) y (.inl o))
        ∂((comb (jointPast x.1)).trialSideKernel D ω)
      = ∫ y, G (expPhysFill D (expPhysProject D x y))
          ∂((comb (jointPast x.1)).trialSideKernel D ω) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = _ := fiber_integral _ (expPhysProject D x) (fun v => G (expPhysFill D v))

end SKSharp.Expand.Proofs
