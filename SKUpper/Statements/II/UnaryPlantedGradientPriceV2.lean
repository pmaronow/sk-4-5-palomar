module
public import SKUpper.Statements.II.PinnedGradientEnergyParts

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace SKUpper

def unaryPlantedPayoff (D : Trial) (Λ : SignedMeasure Level)
    (Ψ : Level × (ℝ × ℝ) → ℝ) (z : Sample D) : ℝ :=
  signedIntegral Λ (fun q => Ψ (q, (plantedPinArgument D q z, 0)))

def unaryPlantedTracePrice (D : Trial) (a : ℝ≥0) (d : Level → ℝ) : ℝ :=
  (4 * (a : ℝ)^2 / (D.N : ℝ)^2) *
    ∫ q, (d q)^2 * plantedPinTrace D q ∂freeMeasure D

def UnaryPlantedCenteredPairingV2Statement : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
    ∀ (Λ : SignedMeasure Level) (a : ℝ≥0) (Ψ : Level × (ℝ × ℝ) → ℝ),
      Measurable Ψ → AnchoredPinTest Λ.totalVariation a Ψ →
      (∀ q, Ψ (q, (0, 0)) = 0) → Λ.totalVariation ≪ freeMeasure D →
      let d := fun q => (Λ.totalVariation.rnDeriv (freeMeasure D) q).toReal
      MemLp d 2 (freeMeasure D) →
      ∀ W : Sample D → ℝ, Measurable W → (∃ B : ℝ, ∀ z, ‖W z‖ ≤ B) →
        (∫ z, W z ∂physicalLaw D) = 0 →
        (∫ z, W z * unaryPlantedPayoff D Λ Ψ z ∂physicalLaw D)^2 ≤
          (∫ z, (W z)^2 ∂physicalLaw D) * unaryPlantedTracePrice D a d

end SKUpper
