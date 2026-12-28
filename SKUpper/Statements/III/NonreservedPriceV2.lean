module
public import SKUpper.Statements.III.RadiusIndependentPriceV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SKUpper

def NonreservedPriceV2Statement : Prop :=
  (∀ D : Trial, nonreservedAbsoluteSum D 0 = 0 ∧ signedNonreservedSum D 0 = 0) ∧
  ∀ β : ℝ, 1 < β → ∃ S : ℝ, 0 < S ∧
  ∀ (Cw Cg P : ℝ), 0 < Cw → 0 < Cg → 0 < P →
  ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    (∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedPricingDomainV2 D K tag i E Kext Δ Cw Cg →
      NonreservedBandPriceV2 D K tag i E Kext P A k S) ∧
    (∀ (D : Trial) (K : Constants D.β) (J : Finset ℕ) (E : ℕ → ExtractionInput)
      (Kext Δ : ℝ), D.β = β → BandFamilyAtV2 D K .hard J E Kext Δ Cw Cg →
      (∑ i ∈ J, nonreservedAbsoluteSum D (orderedTest (extractIndexedV2 D (E i) Kext))) ≤
        A * logSize D.N ^ k * (signedBottom D/signedMass D) + S/(D.N:ℝ)) ∧
    (∀ (D : Trial) (K : Constants D.β) (J : Finset ℕ) (E : ℕ → ExtractionInput)
      (Kext Δ : ℝ), D.β = β → BandFamilyAtV2 D K .middle J E Kext Δ Cw Cg →
      (∑ i ∈ J, nonreservedAbsoluteSum D (orderedTest (extractIndexedV2 D (E i) Kext))) ≤
        A * logSize D.N ^ k * (signedBottom D * (1 + Real.sqrt (defectRatio D))/signedMass D) +
        S/(D.N:ℝ))

end SKUpper
