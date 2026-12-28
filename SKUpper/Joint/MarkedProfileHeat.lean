module
public import SKUpper.MarkedAdapters.PartialVarianceTreeV4

@[expose] public section

namespace SKUpper.Marked

theorem incidentTreeHeatV3_of_normalizedProfiles :
    IncidentNormalizedFiniteScoreControlV4 → IncidentNormalizedRetainedScoresV4 →
      IncidentBondVarianceTreeHeatV3Statement :=
  incidentTreeHeatFromProfilesV4

theorem clockTreeHeatV3_of_normalizedProfiles :
    ClockNormalizedFiniteScoreControlV4 → ClockNormalizedRetainedScoresV4 →
      CompensatingClockRawTreeHeatV3Statement :=
  clockTreeHeatFromProfilesV4

end SKUpper.Marked
