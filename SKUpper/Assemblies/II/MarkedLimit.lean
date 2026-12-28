module
public import SKUpper.Statements.II.MarkedLimit

public section
namespace SKUpper

theorem markedLimit_of_deps :
    MarkedLimitMovingMarkedGridStatement →
    MarkedLimitShiftedStartingStateStatement →
    MarkedLimitPinnedPosteriorLimitStatement →
    MarkedLimitStatement := fun grid restart limit => ⟨grid, restart, limit⟩

end SKUpper
