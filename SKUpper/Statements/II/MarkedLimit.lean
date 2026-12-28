module
public import SKUpper.Statements.II.MarkedLimitParts

@[expose] public section
namespace SKUpper

def MarkedLimitStatement : Prop :=
  MarkedLimitMovingMarkedGridStatement ∧ MarkedLimitShiftedStartingStateStatement ∧
    MarkedLimitPinnedPosteriorLimitStatement

end SKUpper
