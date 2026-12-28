module
public import SKUpper.MarkedAdapters.ActualMarkedNumeratorV4
public import SKUpper.MarkedAdapters.RoundedRankLawV4
public import SKUpper.MarkedAdapters.FiniteProfileRegularityProofV5
public import SKUpper.W.K_marked_finite_profile_score_bound_27f2e0cdf700.Main

public section
namespace SKUpper.Marked

theorem finiteProfileScoreBoundV4 : FiniteProfileScoreBoundV3 :=
  SKUpper.W.K_marked_finite_profile_score_bound_27f2e0cdf700.main

theorem sourceUnnormalizedMomentHeat_from_finiteFiveV4 (remainder : FiveScore.FiniteFiveRemainderV4) :
    SourceUnnormalizedMomentHeatV2 :=
  numeratorHeat_of_retainedProfilesV3 physicalTrialRowsV4 finiteProfileRegularityV5 finiteProfileScoreBoundV4
    (FiveScore.numeratorRetainedFiveScores_of_finiteRemainderV4 FiveScore.roundedRankSectionsV4 remainder)

theorem normalizedMarkedResponse_and_comparison_from_finiteFiveV4 (remainder : FiveScore.FiniteFiveRemainderV4) :
    NormalizedMarkedResponseV2Statement ∧ ProtectedMixedComparisonStatement :=
  normalizedMarkedResponse_and_comparison_from_numeratorV4 (sourceUnnormalizedMomentHeat_from_finiteFiveV4 remainder)

end SKUpper.Marked
