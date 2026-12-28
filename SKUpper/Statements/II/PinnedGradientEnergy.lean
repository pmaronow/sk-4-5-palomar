module
public import SKUpper.Statements.II.PinnedGradientEnergyParts

@[expose] public section
namespace SKUpper

def PinnedGradientEnergyStatement : Prop :=
  PinnedGradientEnergyUnaryGradientPriceStatement ∧ PinnedGradientEnergyTwoSlotGradientPriceStatement

end SKUpper
