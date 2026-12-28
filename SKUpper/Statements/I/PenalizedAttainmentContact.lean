module
public import SKUpper.Statements.I.PenalizedAttainmentContactParts

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def PenalizedContactOnFreeRanks (D : Trial) (C : ℝ → ℝ) : Prop :=
  ∀ᵐ w ∂freeRanks D.s, 2 * canonicalFreeRank D w =
    expectedSelfOverlap D (freeQuantile D w) + C w

def PenalizedAttainmentContactStatement : Prop :=
  PenalizedAttainmentContactCompactCenterMinimumStatement ∧
    ∀ (D : Trial) (C : ℝ → ℝ), Penalized D C → PenalizedContactOnFreeRanks D C

end SKUpper
