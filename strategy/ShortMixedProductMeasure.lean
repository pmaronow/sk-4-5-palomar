module
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {A B C E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace E]
  [Finite A] [Finite B] [Finite C] [Finite E]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] [MeasurableSingletonClass C] [MeasurableSingletonClass E]

theorem integral_weighted_pair_swap {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} {ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : T → ℝ) (Z : Ω → ℝ) (G : T → Ω → ℝ)
    (hi : Integrable (fun z : T×Ω => Z z.2*(f z.1*G z.1 z.2)) (μ.prod ν)) :
    (∫ q,f q*(∫ ω,Z ω*G q ω ∂ν) ∂μ) = ∫ ω,Z ω*(∫ q,f q*G q ω ∂μ) ∂ν := by
  calc
    _ = ∫ q,∫ ω,Z ω*(f q*G q ω) ∂ν ∂μ := by
      apply integral_congr_ae
      exact .of_forall fun q => (integral_const_mul _ _).symm.trans
        (integral_congr_ae (.of_forall fun ω => mul_left_comm (f q) (Z ω) (G q ω)))
    _ = ∫ ω,∫ q,Z ω*(f q*G q ω) ∂μ ∂ν := integral_integral_swap hi
    _ = _ := integral_congr_ae (.of_forall fun _ => integral_const_mul _ _)

theorem integral_weighted_pair_swap_bound {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} {ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : T → ℝ) (Z : Ω → ℝ) (G : T → Ω → ℝ) (hf : Measurable f)
    (hZ : Integrable Z ν) (hG : Measurable (Function.uncurry G)) {B C : ℝ}
    (hB : ∀ t,‖f t‖≤B) (hC : ∀ t ω,‖G t ω‖≤C) :
    (∫ q,f q*(∫ ω,Z ω*G q ω ∂ν) ∂μ) = ∫ ω,Z ω*(∫ q,f q*G q ω ∂μ) ∂ν := by
  apply integral_weighted_pair_swap
  refine (hZ.comp_snd μ).mul_bdd (c := B*C) ((hf.comp measurable_fst).mul hG).aestronglyMeasurable ?_
  exact .of_forall fun z => (norm_mul _ _).trans_le
    (mul_le_mul (hB z.1) (hC z.1 z.2) (norm_nonneg _) ((norm_nonneg _).trans (hB z.1)))

theorem integral_auxiliary_pair (μ : Measure A) (ν : Measure B) (η : Measure C) (τ : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η] [IsFiniteMeasure τ]
    (F : A × E → ℝ) (G : B × C → ℝ) :
    (∫ z : A×(B×(C×E)),G (z.2.1,z.2.2.1)*F (z.1,z.2.2.2) ∂μ.prod (ν.prod (η.prod τ))) =
      (∫ y,G y ∂ν.prod η)*(∫ z,F z ∂μ.prod τ) := by
  rw [integral_prod _ Integrable.of_finite,integral_prod F Integrable.of_finite,integral_prod G Integrable.of_finite,
    ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun a => by
    dsimp only
    rw [integral_prod _ Integrable.of_finite]
    simp_rw [integral_prod (fun z : C×E => G (_,z.1)*F (a,z.2)) Integrable.of_finite,
      integral_const_mul,integral_mul_const]

end
end SKSharp.Heat
