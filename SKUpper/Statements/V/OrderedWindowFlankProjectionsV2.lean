module
public import SKUpper.Statements.V.OrderedWindowIdentityParts

@[expose] public section

noncomputable section

open MeasureTheory Set
namespace SKUpper

def OrderedWindowLaterFlankProjectionV2Statement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 1 < D.β → 0 < D.ρ →
    ∀ (πminus πplus : ProbabilityMeasure Level) (l : Level),
      windowCoreLevel πminus πplus l →
      ∀ᵐ z ∂physicalLaw D,
        selfOverlap D l z ≤ (∫ q, expectedSelfOverlap D q ∂(πplus : Measure Level)) +
          physicalProjection D l (windowScore D πplus) z

def OrderedWindowEarlierFlankProjectionV2Statement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 1 < D.β → 0 < D.ρ →
    ∀ (πminus πplus : ProbabilityMeasure Level) (l : Level),
      windowCoreLevel πminus πplus l →
      ∀ᵐ z ∂physicalLaw D,
        windowFlankDistance D πminus l z =
          selfOverlap D l z - (∫ q, expectedSelfOverlap D q ∂(πminus : Measure Level)) -
            physicalProjection D l (windowScore D πminus) z

end SKUpper
