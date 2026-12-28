module
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Statements.II.HighTail
public import SKUpper.Statements.II.IntegratedCube
public import SKUpper.Statements.II.IntegratedFourth
public import SKUpper.Statements.II.MeanBinTails
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.II.SupportTrace
public import SKUpper.Statements.II.SupportedPairWindows
public import SKUpper.Statements.II.WeightedPlantedVariance

@[expose] public section
namespace SKUpper

def BandThermalTraceOfDepsStatement : Prop :=
  SpinMomentsBracketsStatement → SupportTraceStatement →
  WeightedPlantedVarianceContinuumWeightedEnergyStatement →
  EarlierDirectionCovarianceStatement → BandThermalTraceIdentityStatement →
  BandThermalTraceStatement

def HighTailOfDepsStatement : Prop :=
  SupportTraceStatement → EarlierDirectionCovarianceStatement → SupportedPairWindowsStatement →
  MomentForkMarginalsStatement → HighTailStatement

def IntegratedCubeOfDepsStatement : Prop :=
  BandThermalTraceStatement → MeanBinTailsStatement →
  HighTailStatement → SupportTraceStatement → IntegratedCubeStatement

def IntegratedFourthBandOfDepsStatement : Prop :=
  HighTailStatement → IntegratedCubeStatement → IntegratedFourthBandStatement

def IntegratedFourthFullOfDepsStatement : Prop :=
  HighTailStatement → IntegratedCubeStatement → IntegratedFourthFullStatement

end SKUpper
