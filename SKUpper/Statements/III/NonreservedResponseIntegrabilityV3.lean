module
public import SKUpper.Statements.III.RadiusIndependentPriceV2Parts

@[expose] public section
noncomputable section

open MeasureTheory

namespace SKUpper

structure NonreservedResponseIntegrabilityOn (D : Trial) (π : Measure (Level × Level)) : Prop where
  classes : ∀ c : Fin 13, Integrable (fun z => responseWeight D z * signedClassIntegrand D c z) π
  site : ∀ b : Bool,
    Integrable (fun z => responseWeight D z * orderedEvaluation b (orderedSiteError D) z) π

def NonreservedResponseIntegrabilityV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ) (E : ExtractionInput)
      (Kext Δ Cw Cg : ℝ),
    NonreservedPricingDomainV2 D K tag i E Kext Δ Cw Cg →
    NonreservedResponseIntegrabilityOn D (orderedTest (extractIndexedV2 D E Kext))

end SKUpper
