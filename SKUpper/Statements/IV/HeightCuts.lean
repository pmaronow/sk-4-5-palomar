module
public import SKUpper.Statements.IV.HeightCutsPrices

@[expose] public section
namespace SKUpper

def HeightCutsStatement : Prop :=
  HeightCutsHeightComponentsStatement ∧ HeightCutsEndComponentOwnershipStatement ∧
    HeightCutsHeightIntersectionPriceStatement ∧ HeightCutsSurvivorGapStatement

end SKUpper
