module
public import SKUpper.Definitions.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def QuantileBorelAndPushforwardStatement : Prop :=
  ∀ η : Measure Level, η univ < ⊤ → 0 < η.real univ →
    Measurable (restrictedQuantile η) ∧ rankSlice η 0 (η.real univ) = η

def RankSliceProbabilityStatement : Prop :=
  ∀ η : Measure Level, η univ < ⊤ → 0 < η.real univ →
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ η.real univ → IsProbabilityMeasure (windowLaw η a b)

end SKUpper
