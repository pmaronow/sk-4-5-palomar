module

public import SKUpper.Statements.I.OrdinaryScalarExcess
public import SKUpper.Statements.VI.StableDefect
public import SKUpper.Statements.VI.StableTrace
public import SKPortable.Ledger

@[expose] public section

namespace SKUpper

def StableDefectV2Statement : Prop :=
  OrdinaryScalarExcessStatement → StableTraceStatement →
    SKPortable.StableCostPowersStatement → SKPortable.SublinearAbsorptionStatement →
    StableDefectStatement

end SKUpper
