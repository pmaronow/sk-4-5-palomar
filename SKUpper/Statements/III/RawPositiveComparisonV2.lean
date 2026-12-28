module
public import SKUpper.Definitions.Local.III.SourcePhysicalEndpoint
public import SKUpper.Statements.III.RawPositiveComparison

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper
open QuantitativePaper

def PhysicalSourceEndpointStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (l : ℕ) (G : OriginalTree l), 0 < l → ∀ (color : Fin 2),
    (∀ σ τ : SourceSpin D, sourceFullOverlap D color σ τ =
      overlap D.N (sourcePhysicalSpin D color σ) (sourcePhysicalSpin D color τ)) ∧
    sourcePhysicalSpinsLaw D G color = physicalSpinsLaw D G ∧
    ∀ (i j : Fin l), i ≠ j →
      let q := meetLevel G.level (G.labels i) (G.labels j)
      (sourcePhysicalSpinsLaw D G color).map (fun spins => (spins i, spins j)) =
        (replicaLaw D q).map Prod.snd

def RawPositiveComparisonV2Statement : Prop :=
  RawPositiveComparisonStatement ∧ PhysicalSourceEndpointStatement

end SKUpper
