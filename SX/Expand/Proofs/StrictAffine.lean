module
public import SX.Expand.Statements.StrictBase

open MeasureTheory
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Thermal
open QuantitativePaper

namespace SKSharp.Expand.Proofs

private theorem affine_aux {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B G : Ω → ℝ) (b c : ℝ) (hB : ∫ ω, B ω ∂μ = b) :
    (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 ∧
    (∫ ω, (G ω - c) ∂μ) = (∫ ω, G ω ∂μ) - c ∧
    (∫ ω, (G ω - c) * B ω ∂μ) = (∫ ω, G ω * B ω ∂μ) - b * c ∧
    (∫ ω, (B ω - b) * G ω ∂μ) = (∫ ω, G ω * B ω ∂μ) - b * ∫ ω, G ω ∂μ ∧
    (∫ ω, (B ω - b) * 1 ∂μ) = 0 ∧
    (∫ ω, (B ω - b) * (G ω - c) ∂μ) = ∫ ω, (B ω - b) * G ω ∂μ := by
  have hi : ∀ f : Ω → ℝ, Integrable f μ := fun f => Integrable.of_finite
  have hBb : ∫ ω, (B ω - b) ∂μ = 0 := by
    rw [integral_sub (hi B) (integrable_const b), hB]
    simp
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_sub (hi G) (integrable_const c)]
    simp
  · have h : ∀ ω, (G ω - c) * B ω = G ω * B ω - c * B ω := fun ω => by ring
    simp_rw [h]
    rw [integral_sub (hi _) (hi _), integral_const_mul, hB]
    ring
  · have h : ∀ ω, (B ω - b) * G ω = G ω * B ω - b * G ω := fun ω => by ring
    simp_rw [h]
    rw [integral_sub (hi _) (hi _), integral_const_mul]
  · simp only [mul_one]
    exact hBb
  · have h : ∀ ω, (B ω - b) * (G ω - c) = (B ω - b) * G ω - c * (B ω - b) :=
      fun ω => by ring
    simp_rw [h]
    rw [integral_sub (hi _) (hi _), integral_const_mul, hBb, mul_zero, sub_zero]

public theorem StrictAffine : SKSharp.expStrictAffineStatement := by
  intro D ht X T B G b c
  dsimp only
  intro hB
  have := outcomeSingleton (S := QuantitativePaper.Configuration D.N) (shapeOf T).1
  have := spinLaw_probability (trialCompleted D ht) D.profile.val D.s (shapeOf T).1 (shapeOf T).2
  simp only [CompactTree.namedEval] at hB ⊢
  exact affine_aux _ _ _ b c hB

end SKSharp.Expand.Proofs
