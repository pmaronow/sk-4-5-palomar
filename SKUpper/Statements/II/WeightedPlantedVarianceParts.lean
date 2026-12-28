module
public import SKUpper.Definitions.Local.II.MomentData

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SKUpper

def WeightedPlantedVarianceFinitePosteriorEnergyStatement : Prop :=
  ∀ D : Trial, MomentTrial D →
    (∃ A : Finset Level, freeMeasure D (A : Set Level)ᶜ = 0) →
    ∀ f : Level → ℝ, Measurable f → MemLp f 2 (freeMeasure D) →
    variance (weightedPlantedScore D f) (physicalLaw D) ≤
      4 * ∫ q, (f q)^2 * meanHessianCovariance D q ∂freeMeasure D

def WeightedPlantedVarianceContinuumWeightedEnergyStatement : Prop :=
  ∀ D : Trial, MomentTrial D → ∀ f : Level → ℝ, Measurable f → MemLp f 2 (freeMeasure D) →
    MemLp (weightedPlantedScore D f) 2 (physicalLaw D) ∧
    (∫ z, weightedPlantedScore D f z ∂physicalLaw D) = 0 ∧
    variance (weightedPlantedScore D f) (physicalLaw D) ≤
      4 * (∫ q, (f q)^2 * (meanHessianSquare D q / cdf D q) ∂freeMeasure D) ∧
    variance (weightedPlantedScore D f) (physicalLaw D) ≤
      (16 / clockMass D.N D.β D.ρ) * ∫ q, (f q)^2 / cdf D q ∂freeMeasure D

end SKUpper
