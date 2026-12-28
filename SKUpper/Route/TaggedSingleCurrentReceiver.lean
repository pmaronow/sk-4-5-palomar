module
public import SKUpper.Joint.MarkedRow
public import SKUpper.Marked.Cluster
public import SKUpper.Marked.ClusterExitCount
public import SKUpper.Marked.ClusterInternal
public import SKUpper.Marked.GenealogyCharges
public import SKUpper.Marked.Normalization
public import SKUpper.Marked.PotentialComparisonLimit
public import SKUpper.MarkedAdapters.AttachmentRankIntake
public import SKUpper.MarkedAdapters.AttachmentRealizationV2
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
public import SKUpper.MarkedAdapters.PrescribedSourceAttachmentsV2
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
public import SKUpper.Route.Marked.TaggedFirstRankClosed
public import SKUpper.Route.TaggedSingleChildNativeGrouping
public import SKUpper.Route.TaggedTrialInputs
public import SKUpper.W.K_III_1_9_12556cecc4cc.Main
public import SKUpper.W.K_III_6_6_9b5ee8edbd3c.Main
public import SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
public import SKUpper.W.K_III_6_tagged_singleton_moments_V3_b15f1a1586be.Main

public section
namespace SKUpper.Route

theorem singleForkGrouping_of_twoNativePrices
    (both : SingleTaggedSameSecondBothCutV1Statement)
    (current : SingleFirstSeparateScoreV1Statement) :
    TaggedLaterV3.SingleForkGroupingV3Statement := by
  have p68 : SKUpper.RetainedDyadicPotentialLocalUniformStatement :=
    SKUpper.Marked.retainedDyadicPotentialLocalUniform
  have p69 : SKUpper.RowPotentialJointContinuityStatement :=
    SKUpper.Marked.rowPotentialJointContinuity
  have p70 : SKUpper.Marked.PositiveEdgeStatement :=
    (show SKUpper.RetainedDyadicPotentialLocalUniformStatement → SKUpper.RowPotentialJointContinuityStatement → SKUpper.Marked.PositiveEdgeStatement from SKUpper.markedPositiveEdge_of_retainedPotentials) p68 p69
  have p71 : SKUpper.RowKernelStatement :=
    (show SKUpper.Marked.PositiveEdgeStatement → SKUpper.RowKernelStatement from SKUpper.Marked.rowKernel) p70
  have p79 : SKUpper.VarianceMapTransportStatement :=
    SKUpper.Marked.trialVarianceTransportV4
  have p89 : SKUpper.PhysicalColumnScalarFlowProductStatement :=
    taggedChildScalarFlow
  have p191 : SKUpper.RawNormalizationStatement :=
    SKUpper.Marked.rawNormalizationV4
  have p194 : SKUpper.Marked.ChosenRankSectionsStatement :=
    SKUpper.Marked.chosenRankSectionsV2
  have p195 : SKUpper.CompensatedSourceOldAndFreshAttachmentsStatement :=
    (show SKUpper.RawNormalizationStatement → SKUpper.Marked.ChosenRankSectionsStatement → SKUpper.CompensatedSourceOldAndFreshAttachmentsStatement from SKUpper.Marked.oldAndFreshAttachmentsV2_of_chosenRanks) p191 p194
  have p196 : SKUpper.SourceRealizationStatement :=
    (show SKUpper.CompensatedSourceOldAndFreshAttachmentsStatement → SKUpper.SourceRealizationStatement from SKUpper.Marked.realizationV2_of_sourceAttachments) p195
  have p251 : SKUpper.MiddleTrialConstructionStatement :=
    taggedTrialInputs_native.2
  have p280 : SKUpper.Marked.ClusterInternalCountStatement :=
    SKUpper.Marked.clusterInternalCount
  have p281 : SKUpper.Marked.ClusterExitCountStatement :=
    SKUpper.Marked.clusterExitCount
  have p282 : SKUpper.FieldClusterDegreeStatement :=
    (show SKUpper.Marked.ClusterInternalCountStatement → SKUpper.Marked.ClusterExitCountStatement → SKUpper.FieldClusterDegreeStatement from SKUpper.Marked.fieldClusterDegree) p280 p281
  have p297 : SKUpper.CompensatedSourceMarkedLimitWithAtomsStatement :=
    SKUpper.compensatedSourceMarkedLimitWithAtoms_of_deps
  have p325 : SKUpper.AddressMassStatement :=
    SKUpper.addressMass
  have p326 : SKUpper.TaggedCumulantSumsOutsidePartnerCancellationStatement :=
    (show SKUpper.AddressMassStatement → SKUpper.FieldClusterDegreeStatement → SKUpper.TaggedCumulantSumsOutsidePartnerCancellationStatement from SKUpper.taggedCumulantSumsOutsidePartnerCancellation_of_deps) p325 p282
  have p329 : SKUpper.HardTrialGeometryStatement :=
    taggedTrialInputs_native.1
  have p330 : SKUpper.TaggedRestrictedMassStatement :=
    (show SKUpper.AddressMassStatement → SKUpper.SourceRealizationStatement → SKUpper.TaggedCumulantSumsOutsidePartnerCancellationStatement → SKUpper.HardTrialGeometryStatement → SKUpper.MiddleTrialConstructionStatement → SKUpper.TaggedRestrictedMassStatement from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.main) p325 p196 p326 p329 p251
  have p331 : SKUpper.OldObservationLawStatement :=
    SKUpper.Marked.oldObservationLawV3
  have p332 : SKUpper.TaggedDisconnectedV3.SingletonMomentsV3Statement :=
    (show SKUpper.OldObservationLawStatement → SKUpper.RowKernelStatement → SKUpper.VarianceMapTransportStatement → SKUpper.TaggedDisconnectedV3.SingletonMomentsV3Statement from SKUpper.W.K_III_6_tagged_singleton_moments_V3_b15f1a1586be.main) p331 p71 p79
  exact singleForkGrouping_of_native_scores p89 p79 p297 p332 p330 both current

end SKUpper.Route
