module
public import SKUpper.Statements.III.RadiusIndependentPriceV2Parts

@[expose] public section
namespace SKUpper

def RadiusIndependentPriceV2Statement : Prop :=
  RadiusIndependentPriceRegularRadiusPriceV2Statement ∧
  RadiusIndependentPriceIrregularRadiusPriceV2Statement

end SKUpper
