module

public import SKUpper.Statements.VI.PositiveTerminalComparisonParts
public import SKUpper.Statements.VI.StableMultiplierParts
public import SKUpper.Statements.VI.StableTraceParts

@[expose] public section

namespace SKUpper

def StableTraceBudgetV2Statement : Prop :=
  StableMultiplierUpperResponseFormStatement →
    PositiveTerminalComparisonThreeLeafDirectionTransferStatement →
    StableTraceStableTraceBudgetStatement

end SKUpper
