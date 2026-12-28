module
public import SKUpper.Statements.III.PositiveTaylorPriceParts

@[expose] public section
namespace SKUpper

def PositiveTaylorPriceStatement : Prop :=
  PositiveTaylorPricePositiveThirdMomentStatement ∧ PositiveTaylorPricePositiveFourthMomentStatement ∧
    PositiveTaylorPriceActualTrialWitnessStatement

end SKUpper
