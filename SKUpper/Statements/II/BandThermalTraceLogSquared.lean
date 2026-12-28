module
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.II.SupportTrace
public import SKUpper.Statements.II.WeightedPlantedVariance

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def BandThermalTraceLogSquaredStatement : Prop :=
  BandThermalTraceIdentityStatement ∧
  ∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧
    ∀ D : Trial, D.β = β → MomentTrial D →
      (∀ q ∈ freeSupport D,
        longitudinal D q + physicalThermalSquare D q ≤
          C * logSize D.N ^ 2 / (clockMass D.N D.β D.ρ * cdf D q ^ 2)) ∧
      ∀ v : ℝ, 0 < v →
        (∫ q in {q : Level | v ≤ cdf D q},
          longitudinal D q + physicalThermalSquare D q ∂freeMeasure D) ≤
          C * logSize D.N ^ 2 / (clockMass D.N D.β D.ρ * v)

def BandThermalTraceLogSquaredOfDepsStatement : Prop :=
  SpinMomentsBracketsStatement → SupportTraceStatement →
  WeightedPlantedVarianceContinuumWeightedEnergyStatement →
  EarlierDirectionCovarianceStatement → BandThermalTraceIdentityStatement →
  BandThermalTraceLogSquaredStatement

end SKUpper
