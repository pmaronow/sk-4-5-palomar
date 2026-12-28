module
public import SKUpper.Statements.II.CommonRootWidth
public import SKUpper.Statements.III.ClassifySignedTermsV3

@[expose] public section
noncomputable section

namespace SKUpper

def NonreservedWidthAdmissionV4Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ A Ccmp Cscale k : ℝ,
    1 ≤ A ∧ 1 ≤ Ccmp ∧ 0 < Cscale ∧ 0 ≤ k ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
      (E : ExtractionInput) (Kext Δ Cw Cg : ℝ), D.β = β →
      NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      let Δstar := comparisonWidth D tag A A
      let v := signedBand D i
      (D.N : ℝ)⁻¹ ≤ Δ ∧ (D.N : ℝ)⁻¹ ≤ Δstar ∧
      RootWidthComparison D Δstar Ccmp ∧ Δstar ^ 2 / D.s ≤ Cscale * logSize D.N ^ k ∧
      Δstar ≤ A * logSize D.N ^ A * Δ ∧
      1 + Δstar / v ≤ A * logSize D.N ^ A * (1 + Δ / v) ∧
      ∀ y : ℝ, D.s ≤ y →
        y * (1 + Δstar / y) ^ 2 ≤ y + 2 * Δstar + Cscale * logSize D.N ^ k

def ClassifySignedTermsOriginalAndThermalTermsV4Statement : Prop :=
  NonreservedWidthAdmissionV4Statement → ClassifySignedTermsOriginalAndThermalTermsV3Statement

def ClassifySignedTermsFirstCrossingV4Statement : Prop :=
  NonreservedWidthAdmissionV4Statement → ClassifySignedTermsFirstCrossingV3Statement

def ClassifySignedTermsSecondCrossingV4Statement : Prop :=
  NonreservedWidthAdmissionV4Statement → ClassifySignedTermsSecondCrossingV3Statement

def ClassifySignedTermsFusionWeightDiscrepancyV4Statement : Prop :=
  NonreservedWidthAdmissionV4Statement → ClassifySignedTermsFusionWeightDiscrepancyV3Statement

end SKUpper
