module
public import SKUpper.Statements.VI.StableTraceParts

@[expose] public section
namespace SKUpper

def StableTraceStatement : Prop :=
  StableTraceEndpointFixedCovarianceRangeStatement ∧
    StableTraceCovarianceTraceStatement ∧ StableTraceStrictFuturePenaltyStatement ∧
    StableTraceStableTraceBudgetStatement

end SKUpper
