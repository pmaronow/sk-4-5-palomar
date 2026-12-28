module
public import SKUpper.Route.TaggedTiedFourPairRankScore

@[expose] public section
noncomputable section
open MeasureTheory

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem tiedFour_integrate_pairSuffix {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure γ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : α → ℝ) (B : α × γ → ℝ) (c : ℝ)
    (hA : Measurable A) (hB : Measurable B)
    (bA : ∀ ω, ‖A ω‖ ≤ 1) (bB : ∀ᵐ z ∂μ.prod ν, ‖B z‖ ≤ 1) :
    (∫ ω, 2 * A ω - c * A ω ^ 3 - 2 * (A ω * ∫ w, B (ω,w) ∂ν) ∂μ) =
      2 * (∫ ω, A ω ∂μ) - c * (∫ ω, A ω ^ 3 ∂μ) -
      2 * (∫ w, ∫ ω, A ω * B (ω,w) ∂μ ∂ν) := by
  let J (z : α × γ) := A z.1 * B z
  let K (ω : α) := A ω * ∫ w, B (ω,w) ∂ν
  have hJ : Measurable J := (hA.comp measurable_fst).mul hB
  have iJ : Integrable J (μ.prod ν) :=
    Integrable.of_bound hJ.aestronglyMeasurable 1 (bB.mono fun z hz => by
      rw [norm_mul]
      exact (mul_le_mul (bA z.1) hz (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have kEq (ω : α) : K ω = ∫ w, J (ω,w) ∂ν := (integral_const_mul _ _).symm
  have iK : Integrable K μ := iJ.integral_prod_left.congr (.of_forall fun ω => (kEq ω).symm)
  have iA : Integrable A μ := Integrable.of_bound hA.aestronglyMeasurable 1 (.of_forall bA)
  have iCube : Integrable (fun ω => A ω ^ 3) μ :=
    Integrable.of_bound (hA.pow_const 3).aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (bA ω))
  have i₁ : Integrable (fun ω => 2 * A ω) μ := iA.const_mul 2
  have i₂ : Integrable (fun ω => c * A ω ^ 3) μ := iCube.const_mul c
  have i₃ : Integrable (fun ω => 2 * K ω) μ := iK.const_mul 2
  change (∫ ω, 2 * A ω - c * A ω ^ 3 - 2 * K ω ∂μ) = _
  have kIntegral : (∫ ω, K ω ∂μ) = ∫ w, ∫ ω, J (ω,w) ∂μ ∂ν :=
    (integral_congr_ae (.of_forall kEq)).trans (integral_integral_swap iJ)
  calc
    _ = (∫ ω, 2 * A ω - c * A ω ^ 3 ∂μ) - (∫ ω, 2 * K ω ∂μ) :=
      integral_sub (i₁.sub i₂) i₃
    _ = (∫ ω, 2 * A ω ∂μ) - (∫ ω, c * A ω ^ 3 ∂μ) - (∫ ω, 2 * K ω ∂μ) :=
      congrArg (· - (∫ ω, 2 * K ω ∂μ)) (integral_sub i₁ i₂)
    _ = _ := by rw [integral_const_mul,integral_const_mul,integral_const_mul,kIntegral]

end SKUpper.Route
