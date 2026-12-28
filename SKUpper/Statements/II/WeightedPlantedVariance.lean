module
public import SKUpper.Statements.II.WeightedPlantedVarianceParts

@[expose] public section
namespace SKUpper

def WeightedPlantedVarianceStatement : Prop :=
  WeightedPlantedVarianceFinitePosteriorEnergyStatement ∧
    WeightedPlantedVarianceContinuumWeightedEnergyStatement

end SKUpper
