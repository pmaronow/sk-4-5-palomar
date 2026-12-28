module

public import SKUpper.Assemblies.III.RouteCubicSiteNative
public import SKUpper.Assemblies.III.RouteQuadraticEndpointChange

@[expose] public section

namespace SKUpper.W.K_III_2_4_site_f1ba0c326517

theorem main : SKUpper.PhysicalSourceEndpointStatement →
    SKUpper.CompensatedSourceOldAndFreshAttachmentsStatement →
    SKUpper.RawNormalizationStatement → SKUpper.OrdinaryContactStatement →
    SKUpper.PenalizedSlopeStatement → SKUpper.ActiveCoefficientEndpointChangeStatement :=
  fun _ _ _ contact slope =>
    SKUpper.Route.activeEndpointChange_of_cubicSite
      (SKUpper.Route.activeQuadraticEndpointChange contact slope)
      (SKUpper.Route.CubicSite.endpointChange_native contact slope)

end SKUpper.W.K_III_2_4_site_f1ba0c326517
