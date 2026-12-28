module
public import SKUpper.Statements.V.OrderedWindowIdentityParts

@[expose] public section

namespace SKUpper

def OrderedWindowIdentityStatement : Prop :=
  OrderedWindowIdentityOrderedFlankIdentityStatement ∧
    OrderedWindowIdentityTwoMarkDisplacementStatement

end SKUpper
