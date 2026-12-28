module
public import SKUpper.Statements.III.ActiveRowCorners

public section
namespace SKUpper

theorem activeRowCorners_of_deps :
    ActiveRowCornersPureTaylorCornerStatement → ActiveRowCornersMixedSummedCornerStatement →
    ActiveRowCornersFullSiteTransferStatement → ActiveRowCornersRestoreCoefficientsStatement →
    ActiveRowCornersStatement := fun pure mixed site restore => ⟨pure, mixed, site, restore⟩

end SKUpper
