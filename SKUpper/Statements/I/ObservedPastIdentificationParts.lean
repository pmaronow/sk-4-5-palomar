module
public import SKUpper.Definitions.Local.I.ObservedPast

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal BigOperators

namespace SKUpper

def ObservedPastIdentificationObservationInversionStatement : Prop :=
  ∀ D : Trial, 0 < D.ρ → ∀ q : Level,
    observedPast D q = brownianPast D q ∧
    ∀ z : Sample D,
      QuantitativePaper.disorderVectorBrownian (q : ℝ).toNNReal z.1 =
        (Real.sqrt (fieldSpeed D.β D.ρ))⁻¹ •
          (canonicalObservedState D q z -
            ∫ r in (0 : ℝ)..(q : ℝ),
              QuantitativePaper.vectorMeasureDrift D.profile.val D.β (oldTime D)
                (oldTimeBound D) r.toNNReal z.1.1
                (QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D)
                  (oldTimeBound D) r.toNNReal z.1))

def ObservedPastIdentificationUsualPastTransferStatement : Prop :=
  ∀ (D : Trial) (X : Level → Sample D → QuantitativePaper.Field D.N),
    (∀ᵐ z ∂physicalLaw D, ∀ q : Level, X q z = canonicalObservedState D q z) →
    ∀ q : Level,
      completedObservedPast D (observedPastOf D X) q = completedObservedPast D (observedPast D) q ∧
      augmentedPast (physicalLaw D) (observedPastOf D X) q =
        augmentedPast (physicalLaw D) (observedPast D) q

def ObservedPastIdentificationConditionalVersionStatement : Prop :=
  ObservedPastIdentificationObservationInversionStatement →
  ∀ (D : Trial), 0 < D.ρ → ∀ F : QuantitativePaper.Configuration D.N → ℝ,
    let V := restartedSpinPrediction D F
    Measurable (Function.uncurry V) ∧
    (∀ z, Continuous (fun q : Level => V q z)) ∧
    (∀ q z, |V q z| ≤ ∑ σ, |F σ|) ∧
    ∀ q : Level,
      Measurable[observedPast D q] (V q) ∧
      (V q =ᵐ[physicalLaw D] (physicalLaw D)[(fun z : Sample D => F z.2) | observedPast D q]) ∧
      (V q =ᵐ[physicalLaw D] physicalProjection D q (fun z : Sample D => F z.2))

end SKUpper
