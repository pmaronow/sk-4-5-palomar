module
public import SKUpper.Assemblies.III.PairedSignedPartition
public import SKUpper.Statements.III.MatchedReuseEnergyV3

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SKUpper

def pairedReuseDirectionalEnergy (D : Trial) (z w : Level) : ℝ :=
  ∫ ω, ((∑ i : Fin D.N, Paper.spinSign (ω.2.1 i) * spinMean D w ω.1.1 i) / (D.N : ℝ)) ^ 2
    ∂replicaLaw D z

structure PairedReuseEnergyKernelOnV5 (D : Trial) (η : Level → Measure Level) : Prop where
  finite : ∀ z, IsFiniteMeasure (η z)
  stripMeasurable : Measurable (matchedReuseStripEnergy η)
  integrableTrace :
    Integrable (fun z => longitudinal D z + physicalThermalSquare D z) (freeMeasure D)
  total : ∀ᵐ z ∂freeMeasure D, η z (Ioi z) ≤
    ENNReal.ofReal (longitudinal D z + physicalThermalSquare D z)
  increment : ∀ᵐ z ∂freeMeasure D, ∀ q p : Level, z ≤ q → q ≤ p →
    η z (Ioc q p) =
      ENNReal.ofReal (pairedReuseDirectionalEnergy D z p - pairedReuseDirectionalEnergy D z q)

def PairedReuseEnergyKernelV5Statement : Prop :=
  ∀ (D : Trial), MomentTrial D → ∃ η : Level → Measure Level, PairedReuseEnergyKernelOnV5 D η

def PairedMatchedExteriorOnV5 (D : Trial) (π : Measure (Level × Level))
    (selection : ProtectedReuseSelectionV2 D) : Prop :=
  AEStronglyMeasurable (fun x => responseWeight D x *
    pairedMatchedReuseDifferenceV2 selection x.1 x.2) π ∧
  ∀ᵐ x ∂π, ∀ (h : 0 < x.2 ∧ x.2 < x.1 ∧ x.1 < 1),
    let A := (selection x.1 x.2 h.1 h.2.1 h.2.2).strict.val
    ProtectedReuseChoiceV2.AppendIntegrable A
      (ProtectedReuseChoiceV2.reusePieces D x.1 x.2 A true 3)

def PairedMatchedReusePayoffV5Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      ∀ (selection : ProtectedReuseSelectionV2 D),
      let π := orderedTest (extractIndexedV2 D E Kext)
      PairedMatchedExteriorOnV5 D π selection →
      ∀ η : Level → Measure Level, PairedReuseEnergyKernelOnV5 D η →
      ∀ᵐ x ∂π, |pairedMatchedReuseDifferenceV2 selection x.1 x.2| ≤
        (C * logSize D.N ^ C * signedMesh D) *
          (∫⁻ z, matchedReuseStripEnergy η (x, z) ∂freeMeasure D).toReal

def ClassifySignedTermsMatchedPhysicalReuseV5Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      ∀ (selection : ProtectedReuseSelectionV2 D),
      let π := orderedTest (extractIndexedV2 D E Kext)
      PairedMatchedExteriorOnV5 D π selection →
      Integrable (fun x => responseWeight D x * pairedSignedClassV2 selection 12 x) π ∧
      |pairedSignedClassIntegralV2 selection 12 π| ≤
        C * logSize D.N ^ C * (signedMesh D ^ 2 / (signedMass D * D.s))

end SKUpper
