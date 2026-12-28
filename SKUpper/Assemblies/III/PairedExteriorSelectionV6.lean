module
public import SKUpper.Assemblies.III.PairedProtectedSelectionV6
public import SKUpper.Assemblies.III.PairedRecoveryExteriorChartsV5

@[expose] public section
noncomputable section

open MeasureTheory

namespace SKUpper

def PairedRecoveryExteriorChartsV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∃ (source : SourceChoices D) (realized : RealizedSourceChoices D source),
      let selection := protectedReuseSelectionOfRealizedV6 D source realized
      PairedExteriorChartsOnV5 D selection ∧ PairedRecoveryExteriorChartsOnV5 D selection

def PairedSitePhysicalMeasurabilityV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
    (Kext Δ Cw Cg : ℝ), NonreservedPricingDomainV2 D K tag i E Kext Δ Cw Cg →
    PairedSitePhysicalMeasurableOnV5 D (orderedTest (extractIndexedV2 D E Kext))

end SKUpper
