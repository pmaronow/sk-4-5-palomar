module
public import SKUpper.Statements.III.NonreservedWidthAdmissionV4
public import SKUpper.Assemblies.III.PairedSignedPartition
public import SKUpper.Assemblies.III.SignedOriginalThermalV4

@[expose] public section
noncomputable section
open MeasureTheory

namespace SKUpper

def pairedComponentClassValueV2 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (strict : Bool) (c : Fin 13) (z : Level × Level) : ℝ :=
  protectedReuseOnV2 selection (fun A =>
    if strict then componentClassValueWith D z.2 A.strict.val true c
    else componentClassValueWith D z.2 A.tied.val false c) z.1 z.2

def pairedTiedClassFiveV2 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) : ℝ :=
  weightedResponseIntegral D π (pairedComponentClassValueV2 selection false 4)

def PairedSignedOutsidePartnerCancellationV5Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
    (Kext Δ Cw Cg : ℝ),
    NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
    ∀ selection : ProtectedReuseSelectionV2 D,
    ∀ᵐ z ∂orderedTest (extractIndexedV2 D E Kext),
      pairedComponentClassValueV2 selection true 1 z = 0 ∧
      pairedComponentClassValueV2 selection true 2 z = 0

def PairedSignedOriginalThermalHistoryBoundsV5Statement : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
    ∃ A : ℝ, 0 < A ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      ∀ selection : ProtectedReuseSelectionV2 D,
      let π := orderedTest (extractIndexedV2 D E Kext)
      (∀ c : Fin 13, c = 0 ∨ c = 4 ∨ c = 5 →
        AEStronglyMeasurable (fun z => responseWeight D z * pairedSignedClassV2 selection c z) π) ∧
      AEStronglyMeasurable
        (fun z => responseWeight D z * pairedComponentClassValueV2 selection false 4 z) π ∧
      ∀ᵐ z ∂π, ∀ strict : Bool,
        let r := if strict then z.1 else z.2
        |pairedComponentClassValueV2 selection strict 0 z| ≤
          (A * min (signedBottom D) (signedBand D i)) *
            (momentPower D r .overlap 3 + momentPower D z.2 .overlap 3) ∧
        |pairedComponentClassValueV2 selection strict 4 z| ≤
          (A * signedMesh D) * (thermalMoment D r + thermalMoment D z.2) ∧
        |pairedComponentClassValueV2 selection strict 5 z| ≤
          (A * signedMesh D) * (thermalMoment D r + thermalMoment D z.2)

def ClassifySignedTermsPairedOriginalAndThermalTermsV5Statement : Prop :=
  NonreservedWidthAdmissionV4Statement →
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      ∀ selection : ProtectedReuseSelectionV2 D,
      let π := orderedTest (extractIndexedV2 D E Kext)
      let v := signedBand D i
      let M := signedMass D
      let T := signedMesh D
      let L := C * logSize D.N ^ C
      (∀ c : Fin 13, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 5 →
        Integrable (fun z => responseWeight D z * pairedSignedClassV2 selection c z) π) ∧
      Integrable (fun z => responseWeight D z * pairedComponentClassValueV2 selection false 4 z) π ∧
      |pairedSignedClassIntegralV2 selection 0 π| ≤ L * (min (signedBottom D) v * (1+Δ/v)/M) ∧
      pairedSignedClassIntegralV2 selection 1 π = 0 ∧
      pairedSignedClassIntegralV2 selection 2 π = 0 ∧
      max |pairedSignedClassIntegralV2 selection 4 π| |pairedTiedClassFiveV2 selection π| ≤
        L * (T/(M*v)) ∧
      |pairedSignedClassIntegralV2 selection 5 π| ≤ L * (T/(M*v))

end SKUpper
