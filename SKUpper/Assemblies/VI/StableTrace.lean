module
public import SKUpper.Statements.VI.StableTrace

@[expose] public section
namespace SKUpper

theorem stableTrace_of_deps :
    StableTraceEndpointFixedCovarianceRangeStatement →
    StableTraceCovarianceTraceStatement →
    StableTraceStrictFuturePenaltyStatement →
    StableTraceStableTraceBudgetStatement →
    StableTraceStatement :=
  fun hrange htrace hpenalty hbudget => ⟨hrange, htrace, hpenalty, hbudget⟩

end SKUpper
