module
public import EnergyFiniteScore

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

theorem integral_sum_markIndicators (Q : Measure (VectorDisorderBrownianSample n × Configuration n))
    (H X : VectorDisorderBrownianSample n × Configuration n → ℝ)
    (hX : ∀ σ : Configuration n, Integrable (fun z => H (z.1,σ)*markIndicator σ z.2*X z) Q) :
    (∑ σ : Configuration n, ∫ z, H (z.1,σ)*markIndicator σ z.2*X z ∂Q) = ∫ z, H z*X z ∂Q := by
  rw [← integral_finsetSum _ (fun σ _ => hX σ)]
  exact integral_congr_ae (.of_forall fun z => by
    change (∑ σ : Configuration n,H (z.1,σ)*markIndicator σ z.2*X z) = H z*X z
    rw [Finset.sum_eq_single z.2]
    · rcases z with ⟨ω,σ⟩
      simp [markIndicator]
    · intro σ _ hσ
      have he : z.2 ≠ σ := Ne.symm hσ
      simp [markIndicator,he]
    · simp)

theorem integrable_weighted_markIndicator (Q : Measure (VectorDisorderBrownianSample n × Configuration n))
    [IsFiniteMeasure Q] (H X : VectorDisorderBrownianSample n × Configuration n → ℝ)
    (hH : Measurable H) (hB : ∀ z, ‖H z‖ ≤ 1) (hX : Measurable X)
    (B : ℝ) (hBX : ∀ z, ‖X z‖ ≤ B) (σ : Configuration n) :
    Integrable (fun z => H (z.1,σ)*markIndicator σ z.2*X z) Q := by
  have hm : Measurable (fun z : VectorDisorderBrownianSample n × Configuration n => H (z.1,σ)) :=
    hH.comp (measurable_fst.prodMk measurable_const)
  have hd : Measurable (fun z : VectorDisorderBrownianSample n × Configuration n => markIndicator σ z.2) :=
    (measurable_of_finite (markIndicator σ)).comp measurable_snd
  refine Integrable.of_bound ((hm.mul hd).mul hX).aestronglyMeasurable B (.of_forall fun z => ?_)
  simp only [norm_mul]
  exact ((mul_le_mul (mul_le_mul (hB (z.1,σ)) (markIndicator_bound σ z.2)
    (norm_nonneg _) zero_le_one) (hBX z) (norm_nonneg _) (by norm_num)).trans_eq (by ring))

theorem combine_markedStep (Q : Measure (VectorDisorderBrownianSample n × Configuration n))
    [IsFiniteMeasure Q] (H X Y : VectorDisorderBrownianSample n × Configuration n → ℝ)
    (hH : Measurable H) (hB : ∀ z, ‖H z‖ ≤ 1) (hX : Measurable X) (hY : Measurable Y)
    (B₁ B₂ h E : ℝ) (hBX : ∀ z, ‖X z‖ ≤ B₁) (hBY : ∀ z, ‖Y z‖ ≤ B₂)
    (he : ∀ σ : Configuration n,
      |(∫ z,H (z.1,σ)*markIndicator σ z.2*X z ∂Q)-h*(∫ z,H (z.1,σ)*markIndicator σ z.2*Y z ∂Q)| ≤ E) :
    |(∫ z,H z*X z ∂Q)-h*(∫ z,H z*Y z ∂Q)| ≤ (Fintype.card (Configuration n):ℝ)*E := by
  rw [← integral_sum_markIndicators Q H X (integrable_weighted_markIndicator Q H X hH hB hX B₁ hBX),
    ← integral_sum_markIndicators Q H Y (integrable_weighted_markIndicator Q H Y hH hB hY B₂ hBY),
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun σ _ => he σ).trans_eq (by simp))

end
end SKSharp.Energy
