module
public import SKUpper.Statements.III.ClassifySignedTerms

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SKUpper

def NonreservedActualBandDomain (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (i : ℕ) (E : ExtractionInput) (Kext Δ Cw Cg : ℝ) : Prop :=
  NonreservedBandDomain D K tag i E Kext Δ Cw Cg ∧
  ∃ W k : ℝ, 1 ≤ W ∧ W ≤ Cw ∧ 0 ≤ k ∧ k ≤ Cw ∧ Δ = comparisonWidth D tag W k

def ClassifySignedTermsOriginalAndThermalTermsV2Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomain D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexed D E Kext)
      let v := signedBand D i
      let M := signedMass D
      let T := signedMesh D
      let L := C * logSize D.N ^ C
      |signedClassIntegral D 0 π| ≤ L * (min (signedBottom D) v * (1+Δ/v)/M) ∧
      signedClassIntegral D 1 π = 0 ∧ signedClassIntegral D 2 π = 0 ∧
      max |signedClassIntegral D 4 π| |tiedClassFive D π| ≤ L * (T/(M*v)) ∧
      |signedClassIntegral D 5 π| ≤ L * (T/(M*v))

def CrossingReusePriceV2 (second : Bool) : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomain D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexed D E Kext)
      let v := signedBand D i
      |weightedResponseIntegral D π (fun z => crossingReuseDifference D z.1 z.2 second)| ≤
        C * logSize D.N ^ C * (signedMesh D * (1+Δ/v)/signedMass D)

def ClassifySignedTermsFirstCrossingV2Statement : Prop := CrossingReusePriceV2 false

def ClassifySignedTermsSecondCrossingV2Statement : Prop := CrossingReusePriceV2 true

def ClassifySignedTermsFusionWeightDiscrepancyV2Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomain D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexed D E Kext)
      let v := signedBand D i
      |weightedResponseIntegral D π (fun z => fusionReuseDifference D z.1 z.2)| ≤
        C * logSize D.N ^ C * (signedMesh D * (1+Δ/v)/signedMass D)

def ClassifySignedTermsV2Statement : Prop :=
  ClassifySignedTermsSignedClassPartitionStatement ∧
  ClassifySignedTermsOriginalAndThermalTermsV2Statement ∧
  ClassifySignedTermsDistinctCreationTermsStatement ∧
  ClassifySignedTermsFirstCrossingV2Statement ∧
  ClassifySignedTermsSecondCrossingV2Statement ∧
  ClassifySignedTermsFirstAppendPreimagesStatement ∧
  ClassifySignedTermsSecondAppendPreimagesStatement ∧
  ClassifySignedTermsFusionWeightDiscrepancyV2Statement ∧
  ClassifySignedTermsMatchedPhysicalReuseStatement

end SKUpper
