module
public import SKUpper.Assemblies.III.PairedOriginalThermalReadoutV6
public import SKUpper.Assemblies.III.PairedExteriorSelectionV6

@[expose] public section
noncomputable section

namespace SKUpper

def PairedRecoveryThermalExteriorChartsV7Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∃ (source : SourceChoices D) (realized : RealizedSourceChoices D source),
      let selection := protectedReuseSelectionOfRealizedV6 D source realized
      PairedExteriorChartsOnV5 D selection ∧ PairedRecoveryExteriorChartsOnV5 D selection ∧
        PairedOriginalThermalChartsOnV6 source realized

theorem pairedRecoveryExteriorChartsV6_of_thermalV7
    (charts : PairedRecoveryThermalExteriorChartsV7Statement) : PairedRecoveryExteriorChartsV6Statement := by
  intro D K tag domain
  obtain ⟨source, realized, core, response, _⟩ := charts D K tag domain
  exact ⟨source, realized, core, response⟩

end SKUpper
