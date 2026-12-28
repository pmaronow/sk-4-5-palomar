module

public import SKUpper.Statements.I.OrdinaryScalarExcess
public import SKUpper.Statements.VI.PositiveMultiplierExcess
public import SKUpper.Statements.VI.StableMultiplierParts

@[expose] public section

namespace SKUpper

def StableMultiplierUpperResponseFormV2Statement : Prop :=
  OrdinaryScalarExcessStatement → PositiveMultiplierExcessStatement →
    StableMultiplierUpperResponseFormStatement

end SKUpper
