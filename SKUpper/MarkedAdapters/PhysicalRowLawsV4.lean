module
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
public import SKUpper.MarkedAdapters.IncidentBondPotentialV4
public import SKUpper.MarkedAdapters.SourceRetainedHeatV3
public import SKUpper.Assemblies.III.PrivateColumnDensityJetProof

public section
namespace SKUpper.Marked

theorem physicalTrialRowsV4 : TrialRowsAdmissibleStatement :=
  rows_of_clockData (trialClockData_of_frozen trialVarianceTransportV4)

theorem physicalRowLimitV4 : RowLimitStatement :=
  (physicalNormalizationV3 trialVarianceTransportV4).1

theorem rawNormalizationV4 : RawNormalizationStatement :=
  (physicalNormalizationV3 trialVarianceTransportV4).2

theorem incidentBondPotentialV4 : IncidentBondPotentialHeatV3Statement :=
  incidentBondPotentialV4_of_trialRows physicalTrialRowsV4

theorem privateColumnDensityJetV4 : PrivateColumnDensityJetStatement :=
  privateColumnDensityJet_of_rowLaws physicalRowLimitV4 normalizedRowLawsV3.1 privateColumnEndpointV4

theorem sourceHeatFromFiniteProfilesV4 (reg : FiniteProfileRegularityV3) (bd : FiniteProfileScoreBoundV3)
    (root : RootRetainedPairScoreV3) (within : NumeratorRetainedFiveScoresV3) :
    SourceRootNormalizerHeatV2 ∧ SourceUnnormalizedMomentHeatV2 :=
  ⟨rootHeat_of_retainedProfilesV3 physicalTrialRowsV4 reg bd root,
   numeratorHeat_of_retainedProfilesV3 physicalTrialRowsV4 reg bd within⟩

theorem repeatedSourceJet_from_heatV4 (root : SourceRootNormalizerHeatV2) (within : SourceUnnormalizedMomentHeatV2) :
    CompensatedSourceRepeatedSourceJetStatement :=
  repeatedSourceJetV2_of_rawDerivative (rawDerivativeV2_of_unnormalizedHeat rawNormalizationV4 root within)
    rawNormalizationV4

theorem protectedComparison_from_heatV4 (realize : SourceRealizationStatement)
    (root : SourceRootNormalizerHeatV2) (within : SourceUnnormalizedMomentHeatV2) : ProtectedMixedComparisonStatement :=
  protectedComparisonV3 trialVarianceTransportV4 realize (repeatedSourceJet_from_heatV4 root within)

end SKUpper.Marked
