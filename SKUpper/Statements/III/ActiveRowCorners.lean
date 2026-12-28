module
public import SKUpper.Statements.III.ActiveRowCornersParts

@[expose] public section
namespace SKUpper

def ActiveRowCornersStatement : Prop :=
  ActiveRowCornersPureTaylorCornerStatement ∧ ActiveRowCornersMixedSummedCornerStatement ∧
  ActiveRowCornersFullSiteTransferStatement ∧ ActiveRowCornersRestoreCoefficientsStatement

end SKUpper
