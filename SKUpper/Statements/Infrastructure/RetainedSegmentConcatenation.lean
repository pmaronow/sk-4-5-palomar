module
public import SKUpper.Definitions.RetainedPathDensity

@[expose] public section
noncomputable section

open MeasureTheory Set QuantitativePaper
open scoped ENNReal

namespace SKUpper

def RetainedSegmentConcatenationStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m),
    (∀ a b : Level, Measurable (retainedPathDensity R g a b)) ∧
    ∀ (a b c : Level) (x : Fin m → ℝ) (hab : a ≤ b) (hbc : b ≤ c) (u v : VectorBrownianSample m),
      retainedPathDensity R g a c (gluedRowPath R hR a b c hab hbc x (u, v)) =
        retainedPathDensity R g a b (observedRowPath R hR a b x u) *
          retainedPathDensity R g b c (observedRowPath R hR b c (edgeField R a x u b) v)

end SKUpper
