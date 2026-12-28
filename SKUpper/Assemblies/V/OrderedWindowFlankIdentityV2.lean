module
public import SKUpper.Statements.V.OrderedWindowFlankProjectionsV2
public import SKUpper.Leaves.V.OrderedWindowPastFlankMeasurability

public theorem SKUpper.orderedWindowIdentityOrderedFlankIdentityV2_of_deps :
    SKUpper.OrderedWindowEarlierFlankProjectionV2Statement →
      SKUpper.OrderedWindowLaterFlankProjectionV2Statement →
        SKUpper.SpinMomentsBracketsStatement →
          SKUpper.OrderedWindowIdentityOrderedFlankIdentityStatement := by
  intro hEarlier hLater hSpin D hN hβ hρ
  refine ⟨(hSpin.2.2.1 D hN hρ).2.1, ?_⟩
  intro πminus πplus l hcore
  obtain ⟨hJoint, hDistance⟩ :=
    SKUpper.orderedFlankPastMeasurable_of_spinMomentsBrackets hSpin D hN hρ πminus πplus l hcore
  exact ⟨hJoint, hDistance, hLater D hN hβ hρ πminus πplus l hcore,
    hEarlier D hN hβ hρ πminus πplus l hcore⟩
