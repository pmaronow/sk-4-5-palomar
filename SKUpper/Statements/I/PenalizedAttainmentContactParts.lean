module
public import SKUpper.Definitions.Local.I.FixedCenter

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SKUpper

def PenalizedAttainmentContactRankPenaltyContinuityStatement : Prop :=
  ∀ (D : Trial) (C : ℝ → ℝ), IsCenter D.s C →
    Continuous (fun μ : Profile D.s =>
      rankDistanceSq D.s (canonicalFreeRank (atProfile D μ)) C)

def PenalizedAttainmentContactCompactCenterMinimumStatement : Prop :=
  ∀ (D : Trial) (C : ℝ → ℝ), 0 < D.ρ → IsCenter D.s C →
    ∃ μ : Profile D.s, Penalized (atProfile D μ) C

def PenalizedAttainmentContactSelfConsistentUpdateStatement : Prop :=
  ∀ (D : Trial) (C : ℝ → ℝ), Penalized D C →
    (∃ μ : Profile D.s, ∀ᵐ w ∂freeRanks D.s,
      canonicalFreeRank (atProfile D μ) w =
        (expectedSelfOverlap D (freeQuantile D w) + C w) / 2) ∧
    (∀ᵐ w ∂freeRanks D.s, 2 * canonicalFreeRank D w =
      expectedSelfOverlap D (freeQuantile D w) + C w)

end SKUpper
