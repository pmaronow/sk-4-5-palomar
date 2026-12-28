module
public import Mathlib

@[expose] public section
open scoped BigOperators
namespace SKUpper

def PrivateForkVarianceStatement : Prop :=
  ∀ (A : Type) [Fintype A] (w : A → ℝ),
    (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
    ∀ (R : A → ℝ) (c : ℝ → ℝ),
      (∀ x y, |c x - c y| ≤ |x - y|) →
      let mean := fun f : A → ℝ => ∑ a, w a * f a
      let var := fun f : A → ℝ => ∑ a, w a * (f a - mean f) ^ 2
      (∀ f : A → ℝ,
        var f = (1 / 2 : ℝ) * ∑ a, ∑ b, w a * w b * (f a - f b) ^ 2) ∧
      var (fun a => c (R a)) ≤ var R

end SKUpper
