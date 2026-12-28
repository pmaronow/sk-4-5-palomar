module

public import SKUpper.Statements.I.PenalizedSlope
public import SKUpper.Statements.II.CommonRootWidth
public import SKUpper.Statements.II.IntegratedCube
public import SKUpper.Statements.VI.PositiveTerminalComparisonParts

@[expose] public section

namespace SKUpper

def PositiveTerminalComparisonTwoLeafTraceTransferV2Statement : Prop :=
  OrdinarySupportSlopeStatement → CommonRootWidthStatement → IntegratedCubeStatement →
    PositiveTerminalComparisonTwoLeafTraceTransferStatement

end SKUpper
