module
public import SKUpper.Assemblies.I.AffineVarianceConcavity
public import SKUpper.Assemblies.I.FixedTrialDerivative
public import SKUpper.Assemblies.I.FixedTrialSecant
public import SKUpper.Assemblies.I.MiddleTrialConstruction
public import SKUpper.Assemblies.I.ObjectiveSecant
public import SKUpper.Assemblies.I.ObservedPastIdentification
public import SKUpper.Assemblies.I.OrdinaryContact
public import SKUpper.Assemblies.I.PenalizedAttainmentContact
public import SKUpper.Assemblies.I.PenalizedCenterMinimum
public import SKUpper.Assemblies.I.PenalizedSlope
public import SKUpper.Assemblies.I.ProfileContinuity
public import SKUpper.Assemblies.I.QuantileTangent
public import SKUpper.Assemblies.I.RankSlopeDensity
public import SKUpper.Assemblies.I.SameTimeComparison
public import SKUpper.Assemblies.II.SpinMeanEvolution
public import SKUpper.Assemblies.II.VarianceMapTransport
public import SKUpper.Assemblies.II.VarianceMapTrialInputs
public import SKUpper.Assemblies.III.OriginalMarginal
public import SKUpper.Assemblies.III.PrivateColumnEndpoint
public import SKUpper.W.K_1_3_grid_0bd472350b6e.Main
public import SKUpper.W.K_3_1_1_b4fce20d7b0b.Main
public import SKUpper.W.K_3_1_2_0577e6ab1159.Main
public import SKUpper.W.K_3_1_4_7f8d7c4b647a.Main
public import SKUpper.W.K_3_2_1_fa6d950068a8.Main
public import SKUpper.W.K_3_2_3_264f7bf49b69.Main
public import SKUpper.W.K_3_3_1_6ab5bec8a62b.Main
public import SKUpper.W.K_3_3_2_edad9fc35b7c.Main
public import SKUpper.W.K_4_1_1_b1e8c9b189cf.Main
public import SKUpper.W.K_4_2_1_0d136c31c457.Main
public import SKUpper.W.K_4_4_1_07da86cd398d.Main
public import SKUpper.W.K_4_4_2_5a259e1efb50.Main
public import SKUpper.W.K_5_1a_1_39e91b5a080f.Main
public import SKUpper.W.K_5_1a_2_51677e39e0e3.Main
public import SKUpper.W.K_I_2_1_4df459cbad2b.Main
public import SKUpper.W.K_I_2_2_d908a3d2f1dc.Main
public import SKUpper.W.K_I_2_3_5af720f5a2bd.Main
public import SKUpper.W.K_I_2_4_0693a979993f.Main
public import SKUpper.W.K_I_2_5_996671b95e5b.Main
public import SKUpper.W.K_I_2_6_19f186821fd4.Main
public import SKUpper.W.K_I_5_1_d1b6fb44c6f6.Main
public import SKUpper.W.K_I_5_2_ca643702913b.Main
public import SKUpper.W.K_I_5_3_e1fedcd33932.Main
public import SKUpper.W.K_I_5_4_bbf0dffa756b.Main
public import SKUpper.W.K_I_5_5_2c00d87c3823.Main
public import SKUpper.W.K_I_5_6_4a04e427301a.Main
public import SKUpper.W.K_I_6_1_e4b3e22a8e47.Main
public import SKUpper.W.K_I_6_2_e6b606c2bf5a.Main
public import SKUpper.W.K_I_6_3_1f87a26231da.Main
public import SKUpper.W.K_I_7_2_5b226b935977.Main
public import SKUpper.W.K_I_8_2_1241f69fcd3e.Main
public import SKUpper.W.K_S_OriginalMarginalStatement_1_cc0c8ed62e5e.Main
public import SKUpper.W.K_S_OriginalMarginalStatement_2_39d5b9e83c62.Main

namespace SKUpper.Marked

private theorem trialInputs :
    SKUpper.VarianceMapTransportStatement ∧ SKUpper.PrivateColumnEndpointStatement ∧
    SKUpper.OriginalMarginalStatement ∧ SKUpper.PenalizedSlopeStatement := by
  have ordinaryContact : SKUpper.OrdinaryContactStatement :=
    SKUpper.ordinaryContact_of_deps
  have penalizedAttainmentContactRankPenaltyContinuity : SKUpper.PenalizedAttainmentContactRankPenaltyContinuityStatement :=
    SKUpper.penalizedAttainmentContactRankPenaltyContinuity_of_deps
  have penalizedAttainmentContactCompactCenterMinimum : SKUpper.PenalizedAttainmentContactCompactCenterMinimumStatement :=
    (show SKUpper.PenalizedAttainmentContactRankPenaltyContinuityStatement → SKUpper.PenalizedAttainmentContactCompactCenterMinimumStatement from SKUpper.penalizedAttainmentCompactCenterMinimum_of_deps) penalizedAttainmentContactRankPenaltyContinuity
  have observedPastIdentificationObservationInversion : SKUpper.ObservedPastIdentificationObservationInversionStatement :=
    SKUpper.observedPastIdentificationObservationInversion_of_deps
  have observedPastIdentificationUsualPastTransfer : SKUpper.ObservedPastIdentificationUsualPastTransferStatement :=
    SKUpper.observedPastIdentificationUsualPastTransfer_of_deps
  have observedPastIdentificationConditionalVersion : SKUpper.ObservedPastIdentificationConditionalVersionStatement :=
    (show SKUpper.ObservedPastIdentificationObservationInversionStatement → SKUpper.ObservedPastIdentificationConditionalVersionStatement from SKUpper.W.K_I_6_3_1f87a26231da.main) observedPastIdentificationObservationInversion
  have observedPastIdentification : SKUpper.ObservedPastIdentificationStatement :=
    (show SKUpper.ObservedPastIdentificationObservationInversionStatement → SKUpper.ObservedPastIdentificationUsualPastTransferStatement → SKUpper.ObservedPastIdentificationConditionalVersionStatement → SKUpper.ObservedPastIdentificationStatement from SKUpper.observedPastIdentification_of_deps) observedPastIdentificationObservationInversion observedPastIdentificationUsualPastTransfer observedPastIdentificationConditionalVersion
  have profileContinuity : SKUpper.ProfileContinuityStatement :=
    (show SKUpper.ObservedPastIdentificationStatement → SKUpper.ProfileContinuityStatement from SKUpper.profileContinuity_of_deps) observedPastIdentification
  have quantileTangentFreePositionVelocity : SKUpper.QuantileTangentFreePositionVelocityStatement :=
    (show SKUpper.ProfileContinuityStatement → SKUpper.QuantileTangentFreePositionVelocityStatement from SKUpper.quantileTangentFreePositionVelocity_of_deps) profileContinuity
  have affineVarianceConcavityLabelledGaussianDerivatives : SKUpper.AffineVarianceConcavityLabelledGaussianDerivativesStatement :=
    SKUpper.affineVarianceConcavityLabelledGaussianDerivatives_of_deps
  have affineVarianceConcavityPrefixMartingaleOrthogonality : SKUpper.AffineVarianceConcavityPrefixMartingaleOrthogonalityStatement :=
    SKUpper.affineVarianceConcavityPrefixMartingaleOrthogonality_of_deps
  have affineVarianceConcavityNormalizedPosteriorHessian : SKUpper.AffineVarianceConcavityNormalizedPosteriorHessianStatement :=
    SKUpper.affineVarianceConcavityNormalizedPosteriorHessian_of_deps
  have affineVarianceConcavityCutoffIntegrationByParts : SKUpper.AffineVarianceConcavityCutoffIntegrationByPartsStatement :=
    (show SKUpper.AffineVarianceConcavityPrefixMartingaleOrthogonalityStatement → SKUpper.AffineVarianceConcavityCutoffIntegrationByPartsStatement from SKUpper.affineVarianceConcavityCutoffIntegrationByParts_of_deps) affineVarianceConcavityPrefixMartingaleOrthogonality
  have affineVarianceConcavityEndpointVarianceLimit : SKUpper.AffineVarianceConcavityEndpointVarianceLimitStatement :=
    SKUpper.affineVarianceConcavityEndpointVarianceLimit_of_deps
  have affineVarianceConcavityPosteriorCutoff : SKUpper.AffineVarianceConcavityPosteriorCutoffStatement :=
    (show SKUpper.AffineVarianceConcavityNormalizedPosteriorHessianStatement → SKUpper.AffineVarianceConcavityPosteriorCutoffStatement from SKUpper.W.K_I_2_6_19f186821fd4.main) affineVarianceConcavityNormalizedPosteriorHessian
  have affineVarianceConcavity : SKUpper.AffineVarianceConcavityStatement :=
    (show SKUpper.AffineVarianceConcavityLabelledGaussianDerivativesStatement → SKUpper.AffineVarianceConcavityPrefixMartingaleOrthogonalityStatement → SKUpper.AffineVarianceConcavityNormalizedPosteriorHessianStatement → SKUpper.AffineVarianceConcavityCutoffIntegrationByPartsStatement → SKUpper.AffineVarianceConcavityEndpointVarianceLimitStatement → SKUpper.AffineVarianceConcavityPosteriorCutoffStatement → SKUpper.AffineVarianceConcavityStatement from SKUpper.affineVarianceConcavity_of_deps) affineVarianceConcavityLabelledGaussianDerivatives affineVarianceConcavityPrefixMartingaleOrthogonality affineVarianceConcavityNormalizedPosteriorHessian affineVarianceConcavityCutoffIntegrationByParts affineVarianceConcavityEndpointVarianceLimit affineVarianceConcavityPosteriorCutoff
  have quantileTangentOrderedPositionUpdate : SKUpper.QuantileTangentOrderedPositionUpdateStatement :=
    (show SKUpper.AffineVarianceConcavityStatement → SKUpper.ProfileContinuityStatement → SKUpper.QuantileTangentOrderedPositionUpdateStatement from SKUpper.quantileTangentOrderedPositionUpdate_of_deps) affineVarianceConcavity profileContinuity
  have quantileTangentCompensatorReceipt : SKUpper.QuantileTangentCompensatorReceiptStatement :=
    SKUpper.W.K_3_1_4_7f8d7c4b647a.main
  have quantileTangentFloor : SKUpper.QuantileTangentFloorStatement :=
    (show SKUpper.QuantileTangentFreePositionVelocityStatement → SKUpper.QuantileTangentOrderedPositionUpdateStatement → SKUpper.QuantileTangentCompensatorReceiptStatement → SKUpper.QuantileTangentFloorStatement from SKUpper.quantileTangentFloor_of_deps) quantileTangentFreePositionVelocity quantileTangentOrderedPositionUpdate quantileTangentCompensatorReceipt
  have penalizedAttainmentContactSelfConsistentUpdate : SKUpper.PenalizedAttainmentContactSelfConsistentUpdateStatement :=
    (show SKUpper.QuantileTangentFloorStatement → SKUpper.PenalizedAttainmentContactSelfConsistentUpdateStatement from SKUpper.penalizedAttainmentContactSelfConsistentUpdate_of_deps) quantileTangentFloor
  have penalizedAttainmentContact : SKUpper.PenalizedAttainmentContactStatement :=
    (show SKUpper.PenalizedAttainmentContactCompactCenterMinimumStatement → SKUpper.PenalizedAttainmentContactSelfConsistentUpdateStatement → SKUpper.PenalizedAttainmentContactStatement from SKUpper.penalizedAttainmentContact_of_deps) penalizedAttainmentContactCompactCenterMinimum penalizedAttainmentContactSelfConsistentUpdate
  have massSlideTracesLeftSlideTrace : SKUpper.MassSlideTracesLeftSlideTraceStatement :=
    SKUpper.massSlideTracesLeftSlideTrace_of_deps
  have massSlideTracesRightSlideTrace : SKUpper.MassSlideTracesRightSlideTraceStatement :=
    SKUpper.massSlideTracesRightSlideTrace_of_deps
  have massSlidePenaltyCDF : SKUpper.MassSlidePenaltyCDFStatement :=
    SKUpper.W.K_I_5_3_e1fedcd33932.main
  have massSlideFeasibleCDF : SKUpper.MassSlideFeasibleCDFStatement :=
    SKUpper.W.K_I_5_4_bbf0dffa756b.main
  have massSlideObjectiveVariation : SKUpper.MassSlideObjectiveVariationStatement :=
    (show SKUpper.MassSlideTracesLeftSlideTraceStatement → SKUpper.MassSlideTracesRightSlideTraceStatement → SKUpper.MassSlidePenaltyCDFStatement → SKUpper.MassSlideFeasibleCDFStatement → SKUpper.MassSlideObjectiveVariationStatement from SKUpper.W.K_I_5_5_2c00d87c3823.main) massSlideTracesLeftSlideTrace massSlideTracesRightSlideTrace massSlidePenaltyCDF massSlideFeasibleCDF
  have massSlideSupportPrimitive : SKUpper.MassSlideSupportPrimitiveStatement :=
    (show SKUpper.PenalizedAttainmentContactStatement → SKUpper.MassSlideObjectiveVariationStatement → SKUpper.MassSlideSupportPrimitiveStatement from SKUpper.W.K_I_5_6_4a04e427301a.main) penalizedAttainmentContact massSlideObjectiveVariation
  have penalizedSlopeSupportSlope : SKUpper.PenalizedSlopeSupportSlopeStatement :=
    (show SKUpper.MassSlideSupportPrimitiveStatement → SKUpper.PenalizedAttainmentContactStatement → SKUpper.PenalizedSlopeSupportSlopeStatement from SKUpper.penalizedSlopeSupportSlope_of_deps) massSlideSupportPrimitive penalizedAttainmentContact
  have penalizedSlopeInteriorToTerminal : SKUpper.PenalizedSlopeInteriorToTerminalStatement :=
    (show SKUpper.PenalizedAttainmentContactStatement → SKUpper.PenalizedSlopeInteriorToTerminalStatement from SKUpper.penalizedSlopeInteriorToTerminal_of_deps) penalizedAttainmentContact
  have penalizedSlope : SKUpper.PenalizedSlopeStatement :=
    (show SKUpper.PenalizedSlopeSupportSlopeStatement → SKUpper.PenalizedSlopeInteriorToTerminalStatement → SKUpper.PenalizedSlopeStatement from SKUpper.penalizedSlope_of_deps) penalizedSlopeSupportSlope penalizedSlopeInteriorToTerminal
  have hardTrialCenterGeometry : SKUpper.HardTrialCenterGeometryStatement :=
    SKUpper.W.K_4_1_1_b1e8c9b189cf.main
  have rankSlopeDensityAlmostEverywhereRankSlope : SKUpper.RankSlopeDensityAlmostEverywhereRankSlopeStatement :=
    (show SKUpper.PenalizedAttainmentContactStatement → SKUpper.RankSlopeDensityAlmostEverywhereRankSlopeStatement from SKUpper.rankSlopeDensityAlmostEverywhereRankSlope_of_deps) penalizedAttainmentContact
  have rankSlopeDensityCanonicalRankDensity : SKUpper.RankSlopeDensityCanonicalRankDensityStatement :=
    SKUpper.rankSlopeDensityCanonicalRankDensity_of_deps
  have rankSlopeDensity : SKUpper.RankSlopeDensityStatement :=
    (show SKUpper.RankSlopeDensityAlmostEverywhereRankSlopeStatement → SKUpper.RankSlopeDensityCanonicalRankDensityStatement → SKUpper.RankSlopeDensityStatement from SKUpper.rankSlopeDensity_of_deps) rankSlopeDensityAlmostEverywhereRankSlope rankSlopeDensityCanonicalRankDensity
  have hardTrialFreeLawDensity : SKUpper.HardTrialFreeLawDensityStatement :=
    (show SKUpper.HardTrialCenterGeometryStatement → SKUpper.RankSlopeDensityStatement → SKUpper.HardTrialFreeLawDensityStatement from SKUpper.W.K_4_2_1_0d136c31c457.main) hardTrialCenterGeometry rankSlopeDensity
  have middleCenterGeometry : SKUpper.MiddleCenterGeometryStatement :=
    SKUpper.W.K_4_4_1_07da86cd398d.main
  have sameTimeMismatchMeasure : SKUpper.SameTimeMismatchMeasureStatement :=
    SKUpper.W.K_I_7_2_5b226b935977.main
  have sameTimeComparison : SKUpper.SameTimeComparisonStatement :=
    (show SKUpper.PenalizedAttainmentContactStatement → SKUpper.SameTimeMismatchMeasureStatement → SKUpper.SameTimeComparisonStatement from SKUpper.sameTimeComparison_of_deps) penalizedAttainmentContact sameTimeMismatchMeasure
  have middleTrialFreeLawDensity : SKUpper.MiddleTrialFreeLawDensityStatement :=
    (show SKUpper.MiddleCenterGeometryStatement → SKUpper.RankSlopeDensityStatement → SKUpper.MiddleTrialFreeLawDensityStatement from SKUpper.W.K_4_4_2_5a259e1efb50.main) middleCenterGeometry rankSlopeDensity
  have fixedTrialDerivative : SKUpper.FixedTrialDerivativeStatement :=
    SKUpper.fixedTrialDerivative_of_deps
  have fixedTrialFiniteGridRepresentation : SKUpper.FixedTrialFiniteGridRepresentationStatement :=
    SKUpper.W.K_1_3_grid_0bd472350b6e.main
  have fixedTrialSecant : SKUpper.FixedTrialSecantStatement :=
    (show SKUpper.FixedTrialDerivativeStatement → SKUpper.AffineVarianceConcavityStatement → SKUpper.FixedTrialFiniteGridRepresentationStatement → SKUpper.FixedTrialSecantStatement from SKUpper.fixedTrialSecant_of_deps) fixedTrialDerivative affineVarianceConcavity fixedTrialFiniteGridRepresentation
  have objectiveSecant : SKUpper.ObjectiveSecantStatement :=
    (show SKUpper.FixedTrialSecantStatement → SKUpper.ObjectiveSecantStatement from SKUpper.objectiveSecant_of_deps) fixedTrialSecant
  have middleTrialCore : SKUpper.MiddleTrialCoreStatement :=
    (show SKUpper.MiddleCenterGeometryStatement → SKUpper.PenalizedAttainmentContactStatement → SKUpper.SameTimeComparisonStatement → SKUpper.MiddleTrialFreeLawDensityStatement → SKUpper.ObjectiveSecantStatement → SKUpper.MiddleTrialCoreStatement from SKUpper.middleTrialCore_of_deps) middleCenterGeometry penalizedAttainmentContact sameTimeComparison middleTrialFreeLawDensity objectiveSecant
  have spinMomentsBracketsMeanEvolution : SKUpper.SpinMomentsBracketsMeanEvolutionStatement :=
    SKUpper.spinMomentsBracketsMeanEvolution_of_base
  have varianceMapTransportTrialInputs : SKUpper.VarianceMapTransportTrialInputsStatement :=
    (show SKUpper.OrdinaryContactStatement → SKUpper.PenalizedSlopeStatement → SKUpper.HardTrialFreeLawDensityStatement → SKUpper.MiddleTrialCoreStatement → SKUpper.SpinMomentsBracketsMeanEvolutionStatement → SKUpper.VarianceMapTransportTrialInputsStatement from SKUpper.varianceMapTransportTrialInputs_of_deps) ordinaryContact penalizedSlope hardTrialFreeLawDensity middleTrialCore spinMomentsBracketsMeanEvolution
  have varianceMapTransportAnchorExtension : SKUpper.VarianceMapTransportAnchorExtensionStatement :=
    SKUpper.varianceMapTransportAnchorExtension_of_deps
  have varianceMapTransportWholeProfileTransport : SKUpper.VarianceMapTransportWholeProfileTransportStatement :=
    SKUpper.varianceMapTransportWholeProfileTransport_of_deps
  have varianceMapTransport : SKUpper.VarianceMapTransportStatement :=
    (show SKUpper.VarianceMapTransportTrialInputsStatement → SKUpper.VarianceMapTransportAnchorExtensionStatement → SKUpper.VarianceMapTransportWholeProfileTransportStatement → SKUpper.VarianceMapTransportStatement from SKUpper.varianceMapTransport_of_deps) varianceMapTransportTrialInputs varianceMapTransportAnchorExtension varianceMapTransportWholeProfileTransport
  have pruneToLabelSpan : SKUpper.PruneToLabelSpanStatement :=
    SKUpper.pruneToLabelSpan_of_deps
  have matchLabelledAncestorLevels : SKUpper.MatchLabelledAncestorLevelsStatement :=
    SKUpper.matchLabelledAncestorLevels_of_deps
  have originalMarginal : SKUpper.OriginalMarginalStatement :=
    (show SKUpper.PruneToLabelSpanStatement → SKUpper.MatchLabelledAncestorLevelsStatement → SKUpper.OriginalMarginalStatement from SKUpper.originalMarginal_of_deps) pruneToLabelSpan matchLabelledAncestorLevels
  have privateColumnEndpoint : SKUpper.PrivateColumnEndpointStatement :=
    (show SKUpper.OrdinaryContactStatement → SKUpper.PenalizedSlopeInteriorToTerminalStatement → SKUpper.PrivateColumnEndpointStatement from SKUpper.privateColumnEndpoint_of_deps) ordinaryContact penalizedSlopeInteriorToTerminal
  exact ⟨varianceMapTransport, privateColumnEndpoint, originalMarginal, penalizedSlope⟩

public theorem trialVarianceTransportV4 : SKUpper.VarianceMapTransportStatement := trialInputs.1

public theorem privateColumnEndpointV4 : SKUpper.PrivateColumnEndpointStatement := trialInputs.2.1

public theorem originalMarginalV4 : SKUpper.OriginalMarginalStatement := trialInputs.2.2.1

public theorem trialPenalizedSlopeV4 : SKUpper.PenalizedSlopeStatement := trialInputs.2.2.2

end SKUpper.Marked
