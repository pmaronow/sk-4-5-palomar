module
public import SKUpper.Statements.II.WeightedPlantedVariance

@[expose] public section
namespace SKUpper

theorem weightedPlantedVariance_of_deps :
    WeightedPlantedVarianceFinitePosteriorEnergyStatement →
    WeightedPlantedVarianceContinuumWeightedEnergyStatement →
    WeightedPlantedVarianceStatement :=
  fun finite continuum => ⟨finite, continuum⟩

end SKUpper
