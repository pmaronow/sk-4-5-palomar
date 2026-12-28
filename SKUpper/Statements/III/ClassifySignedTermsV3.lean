module
public import SKUpper.Statements.III.ClassifySignedTermsParts
public import SKUpper.Geometry.Extraction

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SKUpper

def NonreservedBandDomainV3 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (i : ℕ) (E : ExtractionInput) (Kext Δ Cw Cg : ℝ) : Prop :=
  let v := signedBand D i
  let π := orderedTest (extractIndexedV2 D E Kext)
  SectionFive D K tag ∧
  (match tag with | .ordinary => False | .hard | .middle => True) ∧
  0 < D.ρ ∧ 0 < Kext ∧ 0 < v ∧ 0 ≤ Δ ∧
  (∃ (sources : List OwnedInterval) (physicalOrigin cdfOrigin : ℝ),
    ExtractionDomainV2 D E i sources physicalOrigin cdfOrigin) ∧
  Δ^2 ≤ Cw * logSize D.N ^ Cw * D.s ∧
  π.map Prod.snd ≤ E.measure ∧ π.map Prod.fst ≤ (2:ℝ≥0∞) • E.measure ∧
  (∀ᵐ z ∂π, IsPrescribed D z.1 ∧ IsPrescribed D z.2 ∧
    z.2 < z.1 ∧ (z.1 : ℝ) - (z.2 : ℝ) ≤ signedMesh D ∧
    (freeMeasure D).real (Icc z.2 z.1) ≤ signedMesh D ∧
    0 < multiplierGap D z.2 ∧ |responseWeight D z| ≤ 2 ∧
    ∀ w ∈ ({z.1,z.2} : Set Level),
      expectedSelfOverlap D w ≤ Cg * v ∧ (varianceMap D w : ℝ) ≤ Cg * v ∧
      |rightCurvature D (varianceMap D w)| ≤ Cg * signedBottom D ∧
      |rightCurvature D (varianceMap D w)| ≤ Cg * v) ∧
  (∀ w : Level, π.real {z | z.2 ≤ w ∧ w ≤ z.1} ≤ signedMesh D) ∧
  (π = 0 ↔ E.measure = 0)

def NonreservedActualBandDomainV3 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (i : ℕ) (E : ExtractionInput) (Kext Δ Cw Cg : ℝ) : Prop :=
  NonreservedBandDomainV3 D K tag i E Kext Δ Cw Cg ∧
  ∃ W k : ℝ, 1 ≤ W ∧ W ≤ Cw ∧ 0 ≤ k ∧ k ≤ Cw ∧ Δ = comparisonWidth D tag W k

def ClassifySignedTermsOriginalAndThermalTermsV3Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexedV2 D E Kext)
      let v := signedBand D i
      let M := signedMass D
      let T := signedMesh D
      let L := C * logSize D.N ^ C
      |signedClassIntegral D 0 π| ≤ L * (min (signedBottom D) v * (1+Δ/v)/M) ∧
      signedClassIntegral D 1 π = 0 ∧ signedClassIntegral D 2 π = 0 ∧
      max |signedClassIntegral D 4 π| |tiedClassFive D π| ≤ L * (T/(M*v)) ∧
      |signedClassIntegral D 5 π| ≤ L * (T/(M*v))

def ClassifySignedTermsDistinctCreationTermsV3Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexedV2 D E Kext)
      let v := signedBand D i
      let M := signedMass D
      let T := signedMesh D
      let L := C * logSize D.N ^ C
      |signedClassIntegral D 7 π| ≤ L * (T/(M*v)) ∧
      (∀ c : Fin 13, 8 ≤ c.val → c.val ≤ 10 → |signedClassIntegral D c π| ≤ L * (T/M))

def CrossingReusePriceV3 (second : Bool) : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexedV2 D E Kext)
      let v := signedBand D i
      |weightedResponseIntegral D π (fun z => crossingReuseDifference D z.1 z.2 second)| ≤
        C * logSize D.N ^ C * (signedMesh D * (1+Δ/v)/signedMass D)

def ClassifySignedTermsFirstCrossingV3Statement : Prop := CrossingReusePriceV3 false

def ClassifySignedTermsSecondCrossingV3Statement : Prop := CrossingReusePriceV3 true

def ClassifySignedTermsFusionWeightDiscrepancyV3Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexedV2 D E Kext)
      let v := signedBand D i
      |weightedResponseIntegral D π (fun z => fusionReuseDifference D z.1 z.2)| ≤
        C * logSize D.N ^ C * (signedMesh D * (1+Δ/v)/signedMass D)

def ClassifySignedTermsMatchedPhysicalReuseV3Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexedV2 D E Kext)
      |signedClassIntegral D 12 π| ≤
        C * logSize D.N ^ C * (signedMesh D ^ 2/(signedMass D*D.s))

def ClassifySignedTermsV3Statement : Prop :=
  ClassifySignedTermsSignedClassPartitionStatement ∧
  ClassifySignedTermsOriginalAndThermalTermsV3Statement ∧
  ClassifySignedTermsDistinctCreationTermsV3Statement ∧
  ClassifySignedTermsFirstCrossingV3Statement ∧
  ClassifySignedTermsSecondCrossingV3Statement ∧
  ClassifySignedTermsFirstAppendPreimagesStatement ∧
  ClassifySignedTermsSecondAppendPreimagesStatement ∧
  ClassifySignedTermsFusionWeightDiscrepancyV3Statement ∧
  ClassifySignedTermsMatchedPhysicalReuseV3Statement

end SKUpper
