module
public import SKUpper.Definitions.Local.II.PinTests

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
namespace SKUpper

def plantedPinTrace (D : Trial) (q : Level) : ℝ :=
  ∫ z : Sample D, (spinHessian D q z.1 * spinCovariance D q z.1).trace ∂physicalLaw D

def PlantedGradientPriceStatement (L : Type) [MeasurableSpace L]
    (slots : List (L → Level)) : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
  ∀ (Λ : SignedMeasure L) (a : ℝ≥0) (Ψ : L × (ℝ × ℝ) → ℝ),
  AnchoredPinTest Λ.totalVariation a Ψ →
  (∀ slot ∈ slots, Measurable slot ∧ Λ.totalVariation.map slot ≪ freeMeasure D) →
  let ρ := fun q => ((slots.map (fun slot =>
    ((Λ.totalVariation.map slot).rnDeriv (freeMeasure D) q).toReal)).sum)
  MemLp ρ 2 (freeMeasure D) →
  ∃ Ψ₀ : L × (ℝ × ℝ) → ℝ,
    Measurable Ψ₀ ∧ AnchoredPinTest Λ.totalVariation a Ψ₀ ∧
    (∀ p, Ψ₀ (p, (0, 0)) = 0) ∧
    (∀ᵐ p ∂Λ.totalVariation, ∀ x y : ℝ, Ψ₀ (p, (x,y)) = Ψ (p, (x,y)) - Ψ (p, (0,0))) ∧
    let A := fun p z => Ψ₀ (p, ((slots.head?.map (fun slot => plantedPinArgument D (slot p) z)).getD 0,
      ((slots.drop 1).head?.map (fun slot => plantedPinArgument D (slot p) z)).getD 0))
    let square := ∫ z, (signedIntegral Λ (fun p => A p z -
      (∫ w, A p w ∂physicalLaw D)))^2 ∂physicalLaw D
    let traceBound := (4*(a : ℝ)^2 / (D.N : ℝ)^2) *
      ∫ q, (ρ q)^2 * plantedPinTrace D q ∂freeMeasure D
    square ≤ traceBound ∧
    ∀ (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    traceBound ≤ (16*(a : ℝ)^2 / clockMass D.N D.β D.ρ) *
      ∫ q, (ρ q)^2 / cdf D q ∂freeMeasure D

def PinnedGradientEnergyUnaryGradientPriceStatement : Prop :=
  PlantedGradientPriceStatement Level [id]

def PinnedGradientEnergyTwoSlotGradientPriceStatement : Prop :=
  PlantedGradientPriceStatement (Level × Level) [Prod.fst, Prod.snd]

end SKUpper
