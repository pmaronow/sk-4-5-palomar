module
public import SKUpper.Statements.II.RestrictedWindows
public import SKUpper.Statements.II.RestrictedVariance
public import SKUpper.Statements.II.MeanBinTails
public import SKUpper.Statements.II.SupportedPairWindows
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.II.SupportTrace
public import SKUpper.Statements.II.WeightedPlantedVariance

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def RestrictedWindowRanksOfDepsStatement : Prop :=
  RestrictedRankStatement → RestrictedWindowRanksStatement

def RestrictedWindowDensityStatement : Prop :=
  ∀ (D : Trial) (π : Measure Level) (r : ℝ), 0 < r →
    π ≤ ENNReal.ofReal (1 / r) • freeMeasure D →
    ∃ f : Level → ℝ, Measurable f ∧
      π = (freeMeasure D).withDensity (fun w => ENNReal.ofReal (f w)) ∧
      (∀ᵐ w ∂freeMeasure D, f w ∈ Icc 0 (1 / r))

def ProjectedWindowEnergyOfDepsStatement : Prop :=
  WeightedPlantedVarianceContinuumWeightedEnergyStatement →
  RestrictedWindowDensityStatement →
  ProjectedWindowEnergyStatement

def RestrictedVarianceOfDepsStatement : Prop :=
  SpinMomentsBracketsMeanEvolutionStatement → RestrictedWindowsStatement →
  RestrictedVarianceStatement

def MeanBinTailsOfDepsStatement : Prop :=
  RestrictedWindowsStatement → MeanBinTailsStatement

def SupportedPairWindowsOfDepsStatement : Prop :=
  SupportTraceStatement →
  FixedOrderedWindowComparisonsStatement →
  ProjectedWindowEnergyStatement →
  SupportedPairWindowsStatement

end SKUpper
