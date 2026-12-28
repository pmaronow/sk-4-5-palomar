module
public import SKUpper.Definitions.Local.V.Window

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
namespace SKUpper

def OrderedWindowIdentityOrderedFlankIdentityStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 1 < D.β → 0 < D.ρ →
    Monotone (expectedSelfOverlap D) ∧
    ∀ (πminus πplus : ProbabilityMeasure Level) (l : Level),
      windowCoreLevel πminus πplus l →
      let 𝓕 := augmentedPast (physicalLaw D) (observedPast D) l
      let meanMinus := ∫ q, expectedSelfOverlap D q ∂(πminus : Measure Level)
      let meanPlus := ∫ q, expectedSelfOverlap D q ∂(πplus : Measure Level)
      Measurable[MeasurableSpace.prod
        (inferInstance : MeasurableSpace {q : Level // q ≤ l}) 𝓕]
        (fun z : {q : Level // q ≤ l} × Sample D => spinMean D z.1.val z.2.1) ∧
      Measurable[𝓕] (windowFlankDistance D πminus l) ∧
      (∀ᵐ z ∂physicalLaw D,
        selfOverlap D l z ≤
          meanPlus + physicalProjection D l (windowScore D πplus) z) ∧
      (∀ᵐ z ∂physicalLaw D,
        windowFlankDistance D πminus l z =
          selfOverlap D l z - meanMinus -
            physicalProjection D l (windowScore D πminus) z)

def OrderedWindowIdentityTwoMarkDisplacementStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 1 < D.β → 0 < D.ρ →
    ∀ πminus πplus : ProbabilityMeasure Level,
      let meanMinus := ∫ q, expectedSelfOverlap D q ∂(πminus : Measure Level)
      let meanPlus := ∫ q, expectedSelfOverlap D q ∂(πplus : Measure Level)
      (∀ l l' : Level, windowCoreLevel πminus πplus l → windowCoreLevel πminus πplus l' →
        ∀ᵐ z ∂physicalLaw D,
          windowDisplacement D l l' z ≤
            4 * (meanPlus - meanMinus) +
              2 * (|physicalProjection D l (windowScore D πminus) z| +
                |physicalProjection D l (windowScore D πplus) z| +
                |physicalProjection D l' (windowScore D πminus) z| +
                |physicalProjection D l' (windowScore D πplus) z|)) ∧
      (∀ l : Level, windowCoreLevel πminus πplus l →
        ∀ᵐ z ∂physicalLaw D,
          |centeredSelf D l z| ≤ meanPlus - meanMinus +
            |physicalProjection D l (windowScore D πminus) z| +
            |physicalProjection D l (windowScore D πplus) z|)

end SKUpper
