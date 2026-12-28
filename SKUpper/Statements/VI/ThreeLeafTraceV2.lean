module
public import SKUpper.Statements.VI.PositiveTerminalComparisonParts
public import SKUpper.Statements.VI.OrdinaryRankMajorant
public import SKUpper.Statements.II.BandThermalTraceLogSquared
public import SKUpper.Statements.I.PenalizedSlope

@[expose] public section
namespace SKUpper

def ThreeLeafTraceV2Statement : Prop :=
  OrdinarySupportSlopeStatement →
  BandThermalTraceLogSquaredStatement →
  OrdinaryRankMajorantStatement →
  PositiveTerminalComparisonTwoLeafTraceTransferStatement →
  PositiveTerminalComparisonThreeLeafDirectionTransferStatement

end SKUpper
