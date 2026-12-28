module
public import SKUpper.Statements.I.FixedTrialEndpoints

@[expose] public section
noncomputable section
namespace SKUpper

theorem fixedTrialEndpoints_of_deps : FixedTrialEndpointsStatement := by
  intro D _ _
  constructor
  · simpa [fieldFunctional] using
      QuantitativePaper.vectorMeasureFunctional_one D.N D.profile.val D.β D.s
        (ne_of_gt D.floorRange.1)
  · simpa [fieldFunctional, QuantitativePaper.scalarParisiFunctional] using
      QuantitativePaper.vectorMeasureFunctional_zero D.N D.positiveSize D.profile.val D.β
        (ne_of_gt D.positiveBeta) D.s

end SKUpper
