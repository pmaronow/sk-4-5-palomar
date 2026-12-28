module
public import SKUpper.Statements.III.ClassifySignedTermsV3
public import SKUpper.Statements.III.RadiusIndependentPriceParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

def NonreservedPricingDomainV2 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (i : ℕ) (E : ExtractionInput) (Kext Δ Cw Cg : ℝ) : Prop :=
  NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg ∧
  bandScale D.N D.ρ ≤ Cg * signedBand D i

def NonreservedBandPriceV2 (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
    (E : ExtractionInput) (Kext P A k S : ℝ) : Prop :=
  let X := extractIndexedV2 D E Kext
  let π := orderedTest X
  let main := A * logSize D.N ^ k * ((signedBottom D + irregularMiddlePrice D K tag i)/signedMass D)
  let site := S * π.real univ/(D.N:ℝ)
  let error := A * (D.N:ℝ)^(-P)
  NonreservedResponseOn D X ∧
  nonreservedAbsoluteSum D π ≤ main + site + error ∧
  nonreservedCoreAbsoluteSum D π ≤ main + error ∧
  nonreservedSiteAbsoluteSum D π ≤ site

def BandFamilyAtV2 (D : Trial) (K : Constants D.β) (tag : TrialClass) (J : Finset ℕ)
    (E : ℕ → ExtractionInput) (Kext Δ Cw Cg : ℝ) : Prop :=
  (∀ i ∈ J, NonreservedPricingDomainV2 D K tag i (E i) Kext Δ Cw Cg) ∧
  (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (cdfBand D i) (cdfBand D j))

def RadiusIndependentPriceRegularRadiusPriceV2Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ S : ℝ, 0 < S ∧
  ∀ (Cw Cg P : ℝ), 0 < Cw → 0 < Cg → 0 < P →
  ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    (∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedPricingDomainV2 D K tag i E Kext Δ Cw Cg →
      regularSignedBand D K tag i → NonreservedBandPriceV2 D K tag i E Kext P A k S) ∧
    (∀ (D : Trial) (K : Constants D.β) (J : Finset ℕ) (E : ℕ → ExtractionInput)
      (Kext Δ : ℝ), D.β = β → BandFamilyAtV2 D K .hard J E Kext Δ Cw Cg →
      (∑ i ∈ J, nonreservedAbsoluteSum D (orderedTest (extractIndexedV2 D (E i) Kext))) ≤
        A * logSize D.N ^ k * (signedBottom D/signedMass D) + S/(D.N:ℝ))

def RadiusIndependentPriceIrregularRadiusPriceV2Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ S : ℝ, 0 < S ∧
  ∀ (Cw Cg P : ℝ), 0 < Cw → 0 < Cg → 0 < P →
  ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
    (∀ (D : Trial) (K : Constants D.β) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedPricingDomainV2 D K .middle i E Kext Δ Cw Cg →
      ¬ regularSignedBand D K .middle i →
      NonreservedBandPriceV2 D K .middle i E Kext P A k S) ∧
    (∀ (D : Trial) (K : Constants D.β) (J : Finset ℕ) (E : ℕ → ExtractionInput)
      (Kext Δ : ℝ), D.β = β → BandFamilyAtV2 D K .middle J E Kext Δ Cw Cg →
      (∑ i ∈ J, nonreservedAbsoluteSum D (orderedTest (extractIndexedV2 D (E i) Kext))) ≤
        A * logSize D.N ^ k * (signedBottom D * (1 + Real.sqrt (defectRatio D))/signedMass D) +
        S/(D.N:ℝ))

end SKUpper
