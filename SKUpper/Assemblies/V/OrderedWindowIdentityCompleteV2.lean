module
public import SKUpper.Assemblies.V.OrderedWindowFlankIdentityV2
public import SKUpper.Assemblies.V.OrderedWindowEarlierFlankProjectionV2
public import SKUpper.Assemblies.V.OrderedWindowLaterFlankProjectionV2
public import SKUpper.Assemblies.V.OrderedWindowIdentity
public import SKUpper.Leaves.V.OrderedWindowIdentityTwoMarkDisplacement

@[expose] public section

namespace SKUpper

theorem orderedWindowIdentityOrderedFlankIdentityNative_of_spinMomentsBrackets
    (moments : SpinMomentsBracketsStatement) : OrderedWindowIdentityOrderedFlankIdentityStatement :=
  orderedWindowIdentityOrderedFlankIdentityV2_of_deps
    (orderedWindowEarlierFlankProjectionV2_of_spinMomentsBrackets moments)
    (orderedWindowLaterFlankProjectionV2_of_deps moments) moments

theorem orderedWindowIdentityCompleteV2_of_spinMomentsBrackets
    (moments : SpinMomentsBracketsStatement) : OrderedWindowIdentityStatement :=
  orderedWindowIdentity_of_deps
    (orderedWindowIdentityOrderedFlankIdentityNative_of_spinMomentsBrackets moments)
    (orderedWindowIdentityTwoMarkDisplacementNative_of_deps moments
      (orderedWindowIdentityOrderedFlankIdentityNative_of_spinMomentsBrackets moments))

end SKUpper
