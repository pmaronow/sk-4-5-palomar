module
public import SKUpper.Statements.III.PositiveTaylorPrice

public section
namespace SKUpper

theorem positiveTaylorPrice_of_deps :
    PositiveTaylorPricePositiveThirdMomentStatement → PositiveTaylorPricePositiveFourthMomentStatement →
    PositiveTaylorPriceActualTrialWitnessStatement → PositiveTaylorPriceStatement :=
  fun third fourth actual => ⟨third, fourth, actual⟩

end SKUpper
