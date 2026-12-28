module
public import SKUpper.Assemblies.III.RouteProtectedPolarizedJets
public import SKUpper.Route.PolarizedOneOriginal

@[expose] public section

namespace SKUpper.Route

theorem activeConnectedPolarizedReadoutV3 : ActiveConnectedPolarizedReadoutV3Statement :=
  activeConnectedPolarizedReadoutV3_of_protected (fun _ _ _ domain _ _ originals A hA choice =>
    protectedPolarizedReadoutV3 MarkedHeat.repeatedSourceJet domain A hA originals choice)

theorem activeConnectedQuadraticCornerV3 : ActiveConnectedQuadraticCornerStatement :=
  activeConnectedQuadraticCornerV3_of_polarized_readout MarkedHeat.oldAndFreshAttachments
    MarkedHeat.repeatedSourceJet Marked.rawNormalizationV4 activeConnectedPolarizedReadoutV3

end SKUpper.Route
