module
public import SKUpper.Route.Marked.MarkedHeatLaw
public import SKUpper.Route.Marked.IncidentPhysicalHeatLaw
public import SKUpper.Assemblies.III.RoutePureTaylorCorner
public import SKUpper.Statements.III.NormalizedMarkedResponse

@[expose] public section
namespace SKUpper.Route.MarkedHeat

theorem incidentBondHeat : SKUpper.CompensatedSourceIncidentBondHeatStatement :=
  Marked.incidentBondHeatV3_of_parts Marked.incidentBondPotentialV4
    (Marked.IncidentSpatial.incidentTreeHeat_fromAddressedTraceV5
      Marked.IncidentSpatial.physicalAddressedIncidentTrace)

theorem oldAndFreshAttachments : SKUpper.CompensatedSourceOldAndFreshAttachmentsStatement :=
  normalizedResponse.2.2.2.1

theorem independentNormalizer : SKUpper.CompensatedSourceIndependentNormalizerV2Statement :=
  normalizedResponse.2.2.2.2.1

theorem repeatedSourceJet : SKUpper.CompensatedSourceRepeatedSourceJetStatement :=
  normalizedResponse.2.2.2.2.2.2.2

theorem pureTaylorCorner : SKUpper.ActiveRowCornersPureTaylorCornerStatement :=
  SKUpper.Route.activePureTaylorCorner oldAndFreshAttachments repeatedSourceJet

theorem legacyNormalizedResponse
    (independent : SKUpper.CompensatedSourceIndependentNormalizerStatement) :
    SKUpper.NormalizedMarkedResponseStatement :=
  ⟨normalizedResponse.2.1, normalizedResponse.2.2.1, oldAndFreshAttachments, independent,
    normalizedResponse.2.2.2.2.2.1, normalizedResponse.2.2.2.2.2.2.1, repeatedSourceJet⟩

end SKUpper.Route.MarkedHeat
