module
public import SKUpper.Definitions.RetainedRowPath

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SKUpper
open QuantitativePaper

def RetimedCylinderDisintegrationStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m) (hR : AdmissibleRow R) (a b c : Level)
    (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ),
    (vectorBrownianMeasure m).map (observedRowPath R hR a c x) =
    ((vectorBrownianMeasure m).prod (vectorBrownianMeasure m)).map
      (gluedRowPath R hR a b c hab hbc x)

end SKUpper
