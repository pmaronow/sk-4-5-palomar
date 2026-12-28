module
public import SKUpper.Statements.I.PenalizedAttainmentContact

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def CenterRadius (D : Trial) (C : ℝ → ℝ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ᵐ w ∂freeRanks D.s, |canonicalFreeRank D w - C w| ≤ b

def FixedCenterBudget (D : Trial) (C : ℝ → ℝ) (b : ℝ) : Prop :=
  0 ≤ 4 / fieldSpeed D.β D.ρ * trialObjectiveExcess D ∧
  4 / fieldSpeed D.β D.ρ * trialObjectiveExcess D +
    rankDistanceSq D.s (canonicalFreeRank D) C ≤ b^2 ∧
  (∀ᵐ w ∂freeRanks D.s, rankMismatch D w = canonicalFreeRank D w - C w) ∧
  (∫ q, (expectedSelfOverlap D q - (q : ℝ))^2 ∂freeMeasure D) ≤ b^2 ∧
  ∀ η : Measure Level, η ≤ freeMeasure D →
    D.ρ * (∫ q, |expectedSelfOverlap D q - (q : ℝ)| ∂η) ≤
      D.ρ * b * Real.sqrt (η.real univ)

def SameTimeComparisonStatement : Prop :=
  ∀ (D : Trial) (μ : Profile D.s) (C : ℝ → ℝ) (b : ℝ),
    Ordinary (atProfile D μ) → Penalized D C → CenterRadius (atProfile D μ) C b →
      FixedCenterBudget D C b

end SKUpper
