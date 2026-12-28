module
public import SKUpper.Route.TwoRemainingPrices
public import SKUpper.Assemblies.III.RouteSingleSeparateSupportedPhysicalClosed

public section
namespace SKUpper.Route

theorem singleForkGrouping_native : TaggedLaterV3.SingleForkGroupingV3Statement :=
  singleForkGrouping_of_twoNativePrices W.K_route_tagged_same_second_both_cut_V1_4b05508a547f.main
    (singleFirstSeparateScore_of_supportedPhysicalRead singleSeparateSupportedPhysicalRead)

theorem singleForkGrouping_frozen :
    RowKernelStatement → RowPathCompositionStatement → OldObservationLawStatement →
    VarianceMapTransportStatement → CompensatedSourceMarkedLimitWithAtomsStatement →
      TaggedLaterV3.SingleForkGroupingV3Statement :=
  fun _ _ _ _ _ => singleForkGrouping_native

end SKUpper.Route
