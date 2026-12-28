module
public import Mathlib

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def MovingForkVariationStatement : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P],
    ∀ (F : ℝ → MeasurableSpace Ω), Monotone F →
      ∀ (hF : ∀ t, F t ≤ mΩ) (Z W : Lp ℝ 2 P),
      let Pₜ := fun t X => ((condExpL2 ℝ ℝ (hF t) X : lpMeas ℝ ℝ (F t) 2 P) : Lp ℝ 2 P)
      let f := fun t => inner ℝ (Pₜ t Z) (Pₜ t W)
      (∀ a b : ℝ, a ≤ b →
        f b - f a = inner ℝ (Pₜ b Z - Pₜ a Z) (Pₜ b W - Pₜ a W)) ∧
      (∀ t, |f t| ≤ ‖Z‖ * ‖W‖) ∧
      ∀ a b : ℝ, eVariationOn f (Icc a b) ≤ ENNReal.ofReal (‖Z‖ * ‖W‖)

end SKUpper
