module
public import SKUpper.Statements.II.PinnedGradientEnergy

public section
namespace SKUpper

theorem pinnedGradientEnergy_of_deps :
    PinnedGradientEnergyUnaryGradientPriceStatement →
    PinnedGradientEnergyTwoSlotGradientPriceStatement →
    PinnedGradientEnergyStatement := fun unary binary => ⟨unary, binary⟩

end SKUpper
