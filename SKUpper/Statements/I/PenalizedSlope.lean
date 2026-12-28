module
public import SKUpper.Definitions.Local.I.FixedCenter

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def PenalizedSlopeSupportSlopeStatement : Prop :=
  ∀ (D : Trial) (C : ℝ → ℝ), Penalized D C → expectedSelfOverlap D 0 = 0 ∧
    ∀ q ∈ freeSupport D, ∀ z : Level,
      |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤ 4 * |(z : ℝ) - (q : ℝ)|

def PenalizedSlopeInteriorToTerminalStatement : Prop :=
  ∀ (D : Trial) (C : ℝ → ℝ), Penalized D C →
    expectedSelfOverlap D 1 < 1 ∧
    (∀ q ∈ freeSupport D, 1 - expectedSelfOverlap D q ≤ 2 * (1 - (q : ℝ))) ∧
    (∀ q ∈ freeSupport D, (q : ℝ) ≤ (expectedSelfOverlap D 1 + 1) / 2) ∧
    (1 : Level) ∉ freeSupport D

def OrdinarySupportSlopeStatement : Prop :=
  ∀ D : Trial, 1 < D.β → 0 < D.ρ → Ordinary D → ∀ q ∈ freeSupport D, ∀ z : Level,
    |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤ 2 * |(z : ℝ) - (q : ℝ)|

def PenalizedSlopeStatement : Prop :=
  PenalizedSlopeSupportSlopeStatement ∧ PenalizedSlopeInteriorToTerminalStatement ∧
    OrdinarySupportSlopeStatement

end SKUpper
