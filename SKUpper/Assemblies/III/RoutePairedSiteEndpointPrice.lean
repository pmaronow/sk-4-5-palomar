module
public import SKUpper.Assemblies.III.RoutePairedSitePointwiseCost
public import SKUpper.Route.PricedProtectedSiteEndpoint
public import SKUpper.Route.Marked.RestEndpointAgreement
public import SKUpper.Marked.NativeScheduleSelection

@[expose] public section
noncomputable section

namespace SKUpper.Route
open Marked.NativeSchedule (selectedChoices selectedGeometry)

theorem scheduledProtectedEndpointDataV5
    (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement) :
    ScheduledProtectedEndpointDataV5Statement := by
  intro β hβ
  refine ⟨288,by norm_num,?_⟩
  intro D K tag _ domain
  let g := selectedGeometry K tag domain
  refine ⟨selectedChoices K tag domain,g,?_⟩
  intro p q originals
  let A := scheduledProtectedEndpointPacket g originals
  exact ⟨nativeProtectedRestEndpointRowsV5 domain g (decide (q < p)) q,
    RestEndpoint.restQuadratic_eq_active domain.2.2 originals A 1,
    protectedSitePointwiseCost contact slope domain originals A⟩

theorem pairedProtectedQuadraticEndpointV5_native
    (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement) :
    PairedProtectedQuadraticEndpointV5Statement :=
  pairedProtectedQuadraticEndpointV5_of_scheduledPaidData
    (scheduledProtectedEndpointDataV5 contact slope)

end SKUpper.Route
