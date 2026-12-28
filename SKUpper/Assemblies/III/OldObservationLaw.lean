module
public import SKUpper.Statements.III.SubdivideObservedPath
public import SKUpper.Statements.III.PruneJointObservedRecord

public section
namespace SKUpper

theorem oldObservationLaw_of_deps :
    SubdivideObservedPathStatement → PruneJointObservedRecordStatement → OldObservationLawStatement :=
  fun _ prune => prune

end SKUpper
