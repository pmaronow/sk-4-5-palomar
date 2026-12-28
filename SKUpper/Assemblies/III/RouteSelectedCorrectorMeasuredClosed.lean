module

public import SKUpper.Assemblies.III.RouteSingleForkSelectedNativeMajorants
import SKUpper.Assemblies.III.PhysicalSourceEndpointClosedV3
import SKUpper.MarkedAdapters.AttachmentRankIntake
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main

public section
namespace SKUpper.Route

theorem selectedCorrectorMeasuredRows_native : SelectedCorrectorMeasuredRowsStatement := by
  have attached := Marked.oldAndFreshAttachmentsV2_of_chosenRanks
    Marked.rawNormalizationV4 Marked.chosenRankSectionsV2
  have realized := Marked.realizationV2_of_sourceAttachments attached
  have restored := W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.main realized
    Marked.compensatedSourcePrunedRecordV3 physicalSourceEndpointClosedV3
    Marked.trialVarianceTransportV4
  exact selectedCorrectorMeasuredRows_of_nativeRankPrices Marked.trialVarianceTransportV4
    restored Marked.compensatedSourcePrunedRecordV3 singleForkSelectedNativeRowMajorants

end SKUpper.Route
