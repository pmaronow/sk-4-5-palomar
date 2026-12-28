module
public import SKUpper.Route.TaggedSingleCurrentReceiver
public import SKUpper.Route.TaggedTiedCurrentReceiver
public import SKUpper.W.K_route_tagged_same_second_both_cut_V1_4b05508a547f.Main

public section
namespace SKUpper.Route

theorem taggedLaterGroupings_of_two_remaining_prices
    (single : SingleFirstSeparateScoreV1Statement)
    (tied : TiedFourCurrentChildJetV2Statement) :
    (RowKernelStatement → RowPathCompositionStatement → OldObservationLawStatement →
      VarianceMapTransportStatement → CompensatedSourceMarkedLimitWithAtomsStatement →
        TaggedLaterV3.SingleForkGroupingV3Statement) ∧
    (RowKernelStatement → RowPathCompositionStatement → OldObservationLawStatement →
      VarianceMapTransportStatement → CompensatedSourceMarkedLimitWithAtomsStatement →
        TaggedLaterV3.TiedProtectedGroupingV3Statement) :=
  ⟨fun _ _ _ _ _ => singleForkGrouping_of_twoNativePrices
    SKUpper.W.K_route_tagged_same_second_both_cut_V1_4b05508a547f.main single,
   fun _ _ _ _ _ => tiedProtectedGrouping_of_currentSupported tied⟩

end SKUpper.Route
