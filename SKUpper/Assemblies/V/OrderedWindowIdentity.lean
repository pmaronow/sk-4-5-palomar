module
public import SKUpper.Statements.V.OrderedWindowIdentity

@[expose] public section

namespace SKUpper

theorem orderedWindowIdentity_of_deps :
    OrderedWindowIdentityOrderedFlankIdentityStatement →
      OrderedWindowIdentityTwoMarkDisplacementStatement →
      OrderedWindowIdentityStatement :=
  And.intro

end SKUpper
