module
public import SKUpper.Assemblies.Infrastructure.RowPathComposition
public import SKUpper.Proofs.RetimedCylinderDisintegration
public import SKUpper.Leaves.Infrastructure.RetainedSegmentConcatenation

public section

namespace SKUpper

theorem rowPathComposition_of_rowLimit :
    RowLimitStatement → RowPathCompositionStatement :=
  fun h => rowPathComposition_of_deps retimedCylinderDisintegration
    (retainedSegmentConcatenation_of_deps h)

end SKUpper
