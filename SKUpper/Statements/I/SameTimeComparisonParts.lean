module
public import SKUpper.Statements.I.SameTimeComparison

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def SameTimeCenterNormStatement : Prop :=
  ∀ (D : Trial) (C : ℝ → ℝ) (b : ℝ), IsCenter D.s C → CenterRadius D C b →
    rankDistanceSq D.s (canonicalFreeRank D) C ≤ b^2

def SameTimeMismatchMeasureStatement : Prop :=
  ∀ (D : Trial) (C : ℝ → ℝ) (b : ℝ),
    IsCenter D.s C → 0 ≤ b → PenalizedContactOnFreeRanks D C →
    rankDistanceSq D.s (canonicalFreeRank D) C ≤ b^2 →
    (∫ q, (expectedSelfOverlap D q - (q : ℝ))^2 ∂freeMeasure D) ≤ b^2 ∧
    ∀ η : Measure Level, η ≤ freeMeasure D →
      D.ρ * (∫ q, |expectedSelfOverlap D q - (q : ℝ)| ∂η) ≤
        D.ρ * b * Real.sqrt (η.real Set.univ)

end SKUpper
