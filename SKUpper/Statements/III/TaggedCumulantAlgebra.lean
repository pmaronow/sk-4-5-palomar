module
public import SKUpper.Definitions.Local.III.ScalarCumulant

@[expose] public section
open MeasureTheory
namespace SKUpper

def TaggedCumulantAlgebraStatement : Prop :=
  ∀ (I J : Type) [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure I) (ν : I → Measure J) (w : I → ℝ) (z : I → J → ℝ)
    (f : ℝ) (ei efi : I → ℝ) (ej eij efj efij : I → J → ℝ) (dij dfj : ℝ),
    Integrable w μ → Integrable (fun i => w i * ei i) μ →
    Integrable (fun i => w i * ∫ j, z i j * efij i j ∂ν i) μ →
    (∀ i, Integrable (fun j => z i j * ej i j) (ν i) ∧
      Integrable (fun j => z i j * eij i j) (ν i) ∧
      Integrable (fun j => z i j * efj i j) (ν i) ∧
      Integrable (fun j => z i j * efij i j) (ν i)) →
    (∫ i, w i ∂μ) = 0 → (∫ i, w i * ei i ∂μ) = 0 →
    (∀ i, (∫ j, z i j * ej i j ∂ν i) = 0 ∧
      (∫ j, z i j * eij i j ∂ν i) = dij ∧
      (∫ j, z i j * efj i j ∂ν i) = dfj) →
    (∫ i, w i * ∫ j, z i j *
      scalarThirdCumulant f (ei i) (ej i j) (efi i) (efj i j) (eij i j) (efij i j) ∂ν i ∂μ) =
      (∫ i, w i * ∫ j, z i j * efij i j ∂ν i ∂μ)

end SKUpper
