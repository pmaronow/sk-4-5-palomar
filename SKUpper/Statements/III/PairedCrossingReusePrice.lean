module
public import SKUpper.Statements.III.NonreservedWidthAdmissionV4
public import SKUpper.Definitions.Local.III.ProtectedReuseSelectionV2

@[expose] public section
noncomputable section
open MeasureTheory

namespace SKUpper

def PairedCrossingReusePriceV4 (second : Bool) : Prop :=
  ∀ (β Cw Cg : ℝ), 1 < β → 0 < Cw → 0 < Cg →
  ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
      (E : ExtractionInput) (Kext Δ : ℝ), D.β = β → NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg →
      ∀ selection : ProtectedReuseSelectionV2 D,
      let π := orderedTest (extractIndexedV2 D E Kext)
      let G := fun z : Level × Level => pairedCrossingReuseDifferenceV2 selection z.1 z.2 second
      AEStronglyMeasurable (fun z => responseWeight D z * G z) π →
      Integrable (fun z => responseWeight D z * G z) π ∧
      |weightedResponseIntegral D π G| ≤
        C * logSize D.N ^ C * (signedMesh D * (1+Δ/signedBand D i)/signedMass D)

def PairedFirstCrossingReusePriceV4Statement : Prop := PairedCrossingReusePriceV4 false

def PairedSecondCrossingReusePriceV4Statement : Prop := PairedCrossingReusePriceV4 true

end SKUpper
