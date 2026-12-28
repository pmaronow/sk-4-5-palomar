module
public import SKUpper.Statements.III.ClassifySignedTermsV3
public import SKUpper.Statements.II.BandThermalTrace

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SKUpper

def matchedReuseStripEnergy (η : Level → Measure Level)
    (x : (Level × Level) × Level) : ℝ≥0∞ :=
  η x.2 {w | x.2 < x.1.2 ∧ x.1.2 < w ∧ w ≤ x.1.1}

def MatchedReuseNativeEnergyV3Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ A : ℝ, 0 < A ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      let π := orderedTest (extractIndexedV2 D E Kext)
      MomentTrial D ∧
      Integrable (fun z => longitudinal D z + physicalThermalSquare D z) (freeMeasure D) ∧
      ∃ η : Level → Measure Level,
        (∀ z, IsFiniteMeasure (η z)) ∧
        Measurable (matchedReuseStripEnergy η) ∧
        (∀ᵐ z ∂freeMeasure D, η z (Ioi z) ≤
          ENNReal.ofReal (longitudinal D z + physicalThermalSquare D z)) ∧
        ∀ᵐ x ∂π, |matchedReuseDifference D x.1 x.2| ≤
          (A * logSize D.N ^ A * signedMesh D) *
            (∫⁻ z, matchedReuseStripEnergy η (x, z) ∂freeMeasure D).toReal

end SKUpper
