module
public import SKUpper.Route.TaggedSingleChildFirstSeparateOuter
public import SKUpper.Route.TaggedSingleChildFirstOldFreshValue
public import SKUpper.Route.TaggedSingleChildSameFreshUpdated
public import SKUpper.W.K_route_tagged_two_occupied_native_factor_V1_c9d4c7b22226.Main

public section

namespace SKUpper.Route
open TaggedLaterV3

theorem singleForkGrouping_of_native_scores
    (flow : PhysicalColumnScalarFlowProductStatement)
    (variance : VarianceMapTransportStatement)
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (singletons : TaggedDisconnectedV3.SingletonMomentsV3Statement)
    (mass : TaggedRestrictedMassStatement)
    (both : SingleTaggedSameSecondBothCutV1Statement)
    (current : SingleFirstSeparateScoreV1Statement) :
    SingleForkGroupingV3Statement :=
  singleForkGrouping_of_currentRows flow variance source singletons mass
    (singleTaggedOldFreshRows_of_pairScore source flow variance
      SKUpper.W.K_route_tagged_two_occupied_native_factor_V1_c9d4c7b22226.main)
    (singleTaggedSeparateRows_of_score source flow variance current)
    (singleTaggedSameRows_of_bothCut source flow variance both)

end SKUpper.Route
