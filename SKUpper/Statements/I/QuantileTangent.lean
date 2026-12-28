module
public import SKUpper.Statements.I.QuantileTangentParts

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def QuantileTangentFloorStatement : Prop :=
  ∀ (D : Trial) (μ : Profile D.s),
    trialValue (atProfile D μ) - trialValue D ≤
      fieldSpeed D.β D.ρ / 2 * (∫ w, (canonicalFreeRank D w -
        expectedSelfOverlap D (freeQuantile D w)) * freeRankVelocity D μ w ∂freeRanks D.s) +
      fieldSpeed D.β D.ρ / 4 * rankDistanceSq D.s
        (canonicalFreeRank (atProfile D μ)) (canonicalFreeRank D)

def QuantileTangentStatement : Prop :=
  QuantileTangentFloorStatement ∧ QuantileTangentUnrestrictedScalarEndpointStatement

end SKUpper
