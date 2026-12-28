module
public import SKUpper.Assemblies.I.AffineVarianceConcavity
public import SKUpper.Assemblies.I.FixedTrialDerivative
public import SKUpper.Assemblies.I.FixedTrialEndpoints
public import SKUpper.Assemblies.I.FixedTrialSecant
public import SKUpper.Assemblies.I.HardTrialGeometry
public import SKUpper.Assemblies.I.MiddleTrialConstruction
public import SKUpper.Assemblies.I.ObjectiveSecant
public import SKUpper.Assemblies.I.ObservedPastIdentification
public import SKUpper.Assemblies.I.OrdinaryAttainment
public import SKUpper.Assemblies.I.OrdinaryScalarExcess
public import SKUpper.Assemblies.I.OrdinaryShell
public import SKUpper.Assemblies.I.PenalizedAttainmentContact
public import SKUpper.Assemblies.I.PenalizedCenterMinimum
public import SKUpper.Assemblies.I.ProfileContinuity
public import SKUpper.Assemblies.I.QuantileTangent
public import SKUpper.Assemblies.I.RankSlopeDensity
public import SKUpper.Assemblies.I.RightScalarSecant
public import SKUpper.Assemblies.I.SameTimeComparison
public import SKUpper.Assemblies.I.ScalarReferenceComparison
public import SKUpper.Assemblies.I.TwoSecantBudget
public import SKUpper.Assemblies.I.TwoTiltComparison
public import SKUpper.W.K_1_3_grid_0bd472350b6e.Main
public import SKUpper.W.K_2_2_1_446142faf83e.Main
public import SKUpper.W.K_2_2_2_a720817f5bb7.Main
public import SKUpper.W.K_2_2_3_688a16908952.Main
public import SKUpper.W.K_2_2_4_d6abb1e96de8.Main
public import SKUpper.W.K_3_1_1_b4fce20d7b0b.Main
public import SKUpper.W.K_3_1_2_0577e6ab1159.Main
public import SKUpper.W.K_3_1_4_7f8d7c4b647a.Main
public import SKUpper.W.K_3_2_1_fa6d950068a8.Main
public import SKUpper.W.K_3_2_3_264f7bf49b69.Main
public import SKUpper.W.K_4_1_1_b1e8c9b189cf.Main
public import SKUpper.W.K_4_2_1_0d136c31c457.Main
public import SKUpper.W.K_4_2_2_bad386a85d5a.Main
public import SKUpper.W.K_4_2_3_6219538875bc.Main
public import SKUpper.W.K_4_4_1_07da86cd398d.Main
public import SKUpper.W.K_4_4_2_5a259e1efb50.Main
public import SKUpper.W.K_4_4_3_6ca3657c3905.Main
public import SKUpper.W.K_4_4_4_c34012badd1e.Main
public import SKUpper.W.K_I_2_1_4df459cbad2b.Main
public import SKUpper.W.K_I_2_2_d908a3d2f1dc.Main
public import SKUpper.W.K_I_2_3_5af720f5a2bd.Main
public import SKUpper.W.K_I_2_4_0693a979993f.Main
public import SKUpper.W.K_I_2_5_996671b95e5b.Main
public import SKUpper.W.K_I_2_6_19f186821fd4.Main
public import SKUpper.W.K_I_3_2_c79d0245bf60.Main
public import SKUpper.W.K_I_3_2a_d9451d3442cc.Main
public import SKUpper.W.K_I_3_2b_d69f912b5134.Main
public import SKUpper.W.K_I_3_2c_8133e3dcb42a.Main
public import SKUpper.W.K_I_3_2d_cab38d6f4023.Main
public import SKUpper.W.K_I_3_3_154dc038eee7.Main
public import SKUpper.W.K_I_6_1_e4b3e22a8e47.Main
public import SKUpper.W.K_I_6_2_e6b606c2bf5a.Main
public import SKUpper.W.K_I_6_3_1f87a26231da.Main
public import SKUpper.W.K_I_7_2_5b226b935977.Main
public import SKUpper.W.K_I_8_2_1241f69fcd3e.Main
public import SKUpper.W.K_I_9_3_566b8a81ef0a.Main

@[expose] public section
namespace SKUpper.Route

theorem taggedTrialInputs_native : HardTrialGeometryStatement ∧ MiddleTrialConstructionStatement := by
  have p9 : SKUpper.MiddleCenterGeometryStatement :=
    SKUpper.W.K_4_4_1_07da86cd398d.main
  have p10 : SKUpper.PenalizedAttainmentContactRankPenaltyContinuityStatement :=
    SKUpper.penalizedAttainmentContactRankPenaltyContinuity_of_deps
  have p11 : SKUpper.PenalizedAttainmentContactCompactCenterMinimumStatement :=
    (show SKUpper.PenalizedAttainmentContactRankPenaltyContinuityStatement → SKUpper.PenalizedAttainmentContactCompactCenterMinimumStatement from SKUpper.penalizedAttainmentCompactCenterMinimum_of_deps) p10
  have p12 : SKUpper.ObservedPastIdentificationObservationInversionStatement :=
    SKUpper.observedPastIdentificationObservationInversion_of_deps
  have p13 : SKUpper.ObservedPastIdentificationUsualPastTransferStatement :=
    SKUpper.observedPastIdentificationUsualPastTransfer_of_deps
  have p14 : SKUpper.ObservedPastIdentificationConditionalVersionStatement :=
    (show SKUpper.ObservedPastIdentificationObservationInversionStatement → SKUpper.ObservedPastIdentificationConditionalVersionStatement from SKUpper.W.K_I_6_3_1f87a26231da.main) p12
  have p15 : SKUpper.ObservedPastIdentificationStatement :=
    (show SKUpper.ObservedPastIdentificationObservationInversionStatement → SKUpper.ObservedPastIdentificationUsualPastTransferStatement → SKUpper.ObservedPastIdentificationConditionalVersionStatement → SKUpper.ObservedPastIdentificationStatement from SKUpper.observedPastIdentification_of_deps) p12 p13 p14
  have p16 : SKUpper.ProfileContinuityStatement :=
    (show SKUpper.ObservedPastIdentificationStatement → SKUpper.ProfileContinuityStatement from SKUpper.profileContinuity_of_deps) p15
  have p17 : SKUpper.QuantileTangentFreePositionVelocityStatement :=
    (show SKUpper.ProfileContinuityStatement → SKUpper.QuantileTangentFreePositionVelocityStatement from SKUpper.quantileTangentFreePositionVelocity_of_deps) p16
  have p18 : SKUpper.AffineVarianceConcavityLabelledGaussianDerivativesStatement :=
    SKUpper.affineVarianceConcavityLabelledGaussianDerivatives_of_deps
  have p19 : SKUpper.AffineVarianceConcavityPrefixMartingaleOrthogonalityStatement :=
    SKUpper.affineVarianceConcavityPrefixMartingaleOrthogonality_of_deps
  have p20 : SKUpper.AffineVarianceConcavityNormalizedPosteriorHessianStatement :=
    SKUpper.affineVarianceConcavityNormalizedPosteriorHessian_of_deps
  have p21 : SKUpper.AffineVarianceConcavityCutoffIntegrationByPartsStatement :=
    (show SKUpper.AffineVarianceConcavityPrefixMartingaleOrthogonalityStatement → SKUpper.AffineVarianceConcavityCutoffIntegrationByPartsStatement from SKUpper.affineVarianceConcavityCutoffIntegrationByParts_of_deps) p19
  have p22 : SKUpper.AffineVarianceConcavityEndpointVarianceLimitStatement :=
    SKUpper.affineVarianceConcavityEndpointVarianceLimit_of_deps
  have p23 : SKUpper.AffineVarianceConcavityPosteriorCutoffStatement :=
    (show SKUpper.AffineVarianceConcavityNormalizedPosteriorHessianStatement → SKUpper.AffineVarianceConcavityPosteriorCutoffStatement from SKUpper.W.K_I_2_6_19f186821fd4.main) p20
  have p24 : SKUpper.AffineVarianceConcavityStatement :=
    (show SKUpper.AffineVarianceConcavityLabelledGaussianDerivativesStatement → SKUpper.AffineVarianceConcavityPrefixMartingaleOrthogonalityStatement → SKUpper.AffineVarianceConcavityNormalizedPosteriorHessianStatement → SKUpper.AffineVarianceConcavityCutoffIntegrationByPartsStatement → SKUpper.AffineVarianceConcavityEndpointVarianceLimitStatement → SKUpper.AffineVarianceConcavityPosteriorCutoffStatement → SKUpper.AffineVarianceConcavityStatement from SKUpper.affineVarianceConcavity_of_deps) p18 p19 p20 p21 p22 p23
  have p25 : SKUpper.QuantileTangentOrderedPositionUpdateStatement :=
    (show SKUpper.AffineVarianceConcavityStatement → SKUpper.ProfileContinuityStatement → SKUpper.QuantileTangentOrderedPositionUpdateStatement from SKUpper.quantileTangentOrderedPositionUpdate_of_deps) p24 p16
  have p26 : SKUpper.QuantileTangentCompensatorReceiptStatement :=
    SKUpper.W.K_3_1_4_7f8d7c4b647a.main
  have p27 : SKUpper.QuantileTangentFloorStatement :=
    (show SKUpper.QuantileTangentFreePositionVelocityStatement → SKUpper.QuantileTangentOrderedPositionUpdateStatement → SKUpper.QuantileTangentCompensatorReceiptStatement → SKUpper.QuantileTangentFloorStatement from SKUpper.quantileTangentFloor_of_deps) p17 p25 p26
  have p28 : SKUpper.PenalizedAttainmentContactSelfConsistentUpdateStatement :=
    (show SKUpper.QuantileTangentFloorStatement → SKUpper.PenalizedAttainmentContactSelfConsistentUpdateStatement from SKUpper.penalizedAttainmentContactSelfConsistentUpdate_of_deps) p27
  have p29 : SKUpper.PenalizedAttainmentContactStatement :=
    (show SKUpper.PenalizedAttainmentContactCompactCenterMinimumStatement → SKUpper.PenalizedAttainmentContactSelfConsistentUpdateStatement → SKUpper.PenalizedAttainmentContactStatement from SKUpper.penalizedAttainmentContact_of_deps) p11 p28
  have p30 : SKUpper.SameTimeMismatchMeasureStatement :=
    SKUpper.W.K_I_7_2_5b226b935977.main
  have p31 : SKUpper.SameTimeComparisonStatement :=
    (show SKUpper.PenalizedAttainmentContactStatement → SKUpper.SameTimeMismatchMeasureStatement → SKUpper.SameTimeComparisonStatement from SKUpper.sameTimeComparison_of_deps) p29 p30
  have p32 : SKUpper.RankSlopeDensityAlmostEverywhereRankSlopeStatement :=
    (show SKUpper.PenalizedAttainmentContactStatement → SKUpper.RankSlopeDensityAlmostEverywhereRankSlopeStatement from SKUpper.rankSlopeDensityAlmostEverywhereRankSlope_of_deps) p29
  have p33 : SKUpper.RankSlopeDensityCanonicalRankDensityStatement :=
    SKUpper.rankSlopeDensityCanonicalRankDensity_of_deps
  have p34 : SKUpper.RankSlopeDensityStatement :=
    (show SKUpper.RankSlopeDensityAlmostEverywhereRankSlopeStatement → SKUpper.RankSlopeDensityCanonicalRankDensityStatement → SKUpper.RankSlopeDensityStatement from SKUpper.rankSlopeDensity_of_deps) p32 p33
  have p35 : SKUpper.MiddleTrialFreeLawDensityStatement :=
    (show SKUpper.MiddleCenterGeometryStatement → SKUpper.RankSlopeDensityStatement → SKUpper.MiddleTrialFreeLawDensityStatement from SKUpper.W.K_4_4_2_5a259e1efb50.main) p9 p34
  have p36 : SKUpper.FixedTrialDerivativeStatement :=
    SKUpper.fixedTrialDerivative_of_deps
  have p37 : SKUpper.FixedTrialFiniteGridRepresentationStatement :=
    SKUpper.W.K_1_3_grid_0bd472350b6e.main
  have p38 : SKUpper.FixedTrialSecantStatement :=
    (show SKUpper.FixedTrialDerivativeStatement → SKUpper.AffineVarianceConcavityStatement → SKUpper.FixedTrialFiniteGridRepresentationStatement → SKUpper.FixedTrialSecantStatement from SKUpper.fixedTrialSecant_of_deps) p36 p24 p37
  have p39 : SKUpper.ObjectiveSecantStatement :=
    (show SKUpper.FixedTrialSecantStatement → SKUpper.ObjectiveSecantStatement from SKUpper.objectiveSecant_of_deps) p38
  have p40 : SKUpper.MiddleTrialCoreStatement :=
    (show SKUpper.MiddleCenterGeometryStatement → SKUpper.PenalizedAttainmentContactStatement → SKUpper.SameTimeComparisonStatement → SKUpper.MiddleTrialFreeLawDensityStatement → SKUpper.ObjectiveSecantStatement → SKUpper.MiddleTrialCoreStatement from SKUpper.middleTrialCore_of_deps) p9 p29 p31 p35 p39
  have p41 : SKUpper.HalfTimeSecantStatement :=
    (show SKUpper.FixedTrialDerivativeStatement → SKUpper.FixedTrialSecantStatement → SKUpper.HalfTimeSecantStatement from SKUpper.halfTimeSecant_of_deps) p36 p38
  have p42 : SKUpper.FixedTrialEndpointsStatement :=
    SKUpper.fixedTrialEndpoints_of_deps
  have p43 : SKUpper.RightScalarSecantStatement :=
    (show SKUpper.FixedTrialEndpointsStatement → SKUpper.FixedTrialDerivativeStatement → SKUpper.FixedTrialSecantStatement → SKUpper.RightScalarSecantStatement from SKUpper.rightScalarSecant_of_deps) p42 p36 p38
  have p44 : SKUpper.ScalarReferenceComparisonReferenceSupportStatement :=
    SKUpper.scalarReferenceComparisonReferenceSupport
  have p45 : SKUpper.ScalarReferenceGrowthStatement :=
    (show SKUpper.ScalarReferenceComparisonReferenceSupportStatement → SKUpper.ScalarReferenceGrowthStatement from SKUpper.scalarReferenceGrowth_of_deps) p44
  have p46 : SKUpper.ScalarReferenceControlTaylorStatement :=
    (show SKUpper.ScalarReferenceComparisonReferenceSupportStatement → SKUpper.ScalarReferenceControlTaylorStatement from SKUpper.W.K_I_3_2a_d9451d3442cc.main) p44
  have p47 : SKUpper.ScalarReferenceShiftIsometryStatement :=
    SKUpper.W.K_I_3_2b_d69f912b5134.main
  have p48 : SKUpper.ScalarReferenceWeightedLeftSumLimitStatement :=
    SKUpper.W.K_I_3_2c_8133e3dcb42a.main
  have p49 : SKUpper.ScalarReferenceWeightedLeftSumFourthStatement :=
    SKUpper.W.K_I_3_2d_cab38d6f4023.main
  have p50 : SKUpper.ScalarReferenceShiftFourthMomentStatement :=
    (show SKUpper.ScalarReferenceControlTaylorStatement → SKUpper.ScalarReferenceWeightedLeftSumLimitStatement → SKUpper.ScalarReferenceWeightedLeftSumFourthStatement → SKUpper.ScalarReferenceShiftFourthMomentStatement from SKUpper.scalarReferenceShiftFourthMoment_of_deps) p46 p48 p49
  have p51 : SKUpper.ScalarReferenceMultiplierLowerStatement :=
    SKUpper.scalarReferenceMultiplierLower
  have p52 : SKUpper.ScalarReferenceComparisonPrimitiveCoercivityStatement :=
    (show SKUpper.ScalarReferenceControlTaylorStatement → SKUpper.ScalarReferenceShiftIsometryStatement → SKUpper.ScalarReferenceShiftFourthMomentStatement → SKUpper.ScalarReferenceMultiplierLowerStatement → SKUpper.ScalarReferenceComparisonPrimitiveCoercivityStatement from SKUpper.scalarReferenceComparisonPrimitiveCoercivity_of_deps) p46 p47 p50 p51
  have p53 : SKUpper.ScalarReferenceComparisonRootInterpolationStatement :=
    (show SKUpper.ScalarReferenceGrowthStatement → SKUpper.ScalarReferenceComparisonPrimitiveCoercivityStatement → SKUpper.ScalarReferenceComparisonRootInterpolationStatement from SKUpper.scalarReferenceComparisonRootInterpolation_of_deps) p45 p52
  have p54 : SKUpper.OrdinaryRankVarianceStatement :=
    SKUpper.ordinaryShellRankVarianceNative
  have p55 : SKUpper.OrdinaryShellVarianceSumStatement :=
    (show SKUpper.ScalarReferenceComparisonRootInterpolationStatement → SKUpper.OrdinaryRankVarianceStatement → SKUpper.OrdinaryShellVarianceSumStatement from SKUpper.W.K_2_2_1_446142faf83e.main) p53 p54
  have p56 : SKUpper.OrdinaryShellThermalSplitStatement :=
    SKUpper.W.K_2_2_2_a720817f5bb7.main
  have p57 : SKUpper.OrdinaryShellRankSumStatement :=
    (show SKUpper.OrdinaryShellVarianceSumStatement → SKUpper.OrdinaryShellThermalSplitStatement → SKUpper.OrdinaryShellRankSumStatement from SKUpper.ordinaryShellRankSum_of_deps) p55 p56
  have p58 : SKUpper.OrdinaryAttainmentStatement :=
    SKUpper.ordinaryAttainment_of_deps
  have p59 : SKUpper.TwoTiltComparisonStatement :=
    SKUpper.twoTiltComparison_of_deps
  have p60 : SKUpper.OrdinaryScalarExcessStatement :=
    (show SKUpper.FixedTrialEndpointsStatement → SKUpper.FixedTrialDerivativeStatement → SKUpper.FixedTrialSecantStatement → SKUpper.OrdinaryAttainmentStatement → SKUpper.TwoTiltComparisonStatement → SKUpper.OrdinaryScalarExcessStatement from SKUpper.ordinaryScalarExcess_of_deps) p42 p36 p38 p58 p59
  have p61 : SKUpper.OrdinaryShellYoungStatement :=
    (show SKUpper.OrdinaryShellRankSumStatement → SKUpper.OrdinaryScalarExcessStatement → SKUpper.OrdinaryShellYoungStatement from SKUpper.W.K_2_2_3_688a16908952.main) p57 p60
  have p62 : SKUpper.OrdinaryShellWindowStatement :=
    (show SKUpper.OrdinaryShellYoungStatement → SKUpper.OrdinaryScalarExcessStatement → SKUpper.OrdinaryShellWindowStatement from SKUpper.W.K_2_2_4_d6abb1e96de8.main) p61 p60
  have p63 : SKUpper.OrdinaryShellStatement :=
    (show SKUpper.OrdinaryShellYoungStatement → SKUpper.OrdinaryShellWindowStatement → SKUpper.OrdinaryShellStatement from SKUpper.ordinaryShell_of_deps) p61 p62
  have p64 : SKUpper.TwoSecantUniformBudgetStatement :=
    (show SKUpper.HalfTimeSecantStatement → SKUpper.RightScalarSecantStatement → SKUpper.OrdinaryShellStatement → SKUpper.TwoSecantUniformBudgetStatement from SKUpper.W.K_I_9_3_566b8a81ef0a.main) p41 p43 p63
  have p65 : SKUpper.TwoSecantBudgetStatement :=
    (show SKUpper.HalfTimeSecantStatement → SKUpper.RightScalarSecantStatement → SKUpper.TwoSecantUniformBudgetStatement → SKUpper.TwoSecantBudgetStatement from SKUpper.twoSecantBudget_of_deps) p41 p43 p64
  have p66 : SKUpper.MiddleTrialDefectBudgetStatement :=
    (show SKUpper.MiddleTrialCoreStatement → SKUpper.TwoSecantBudgetStatement → SKUpper.MiddleTrialDefectBudgetStatement from SKUpper.W.K_4_4_3_6ca3657c3905.main) p40 p65
  have p245 : SKUpper.HardTrialCenterGeometryStatement :=
    SKUpper.W.K_4_1_1_b1e8c9b189cf.main
  have p250 : SKUpper.MiddleNodeAllowanceStatement :=
    SKUpper.W.K_4_4_4_c34012badd1e.main
  have p251 : SKUpper.MiddleTrialConstructionStatement :=
    (show SKUpper.MiddleTrialCoreStatement → SKUpper.MiddleTrialDefectBudgetStatement → SKUpper.MiddleNodeAllowanceStatement → SKUpper.MiddleTrialConstructionStatement from SKUpper.middleTrialConstruction_of_deps) p40 p66 p250
  have p255 : SKUpper.HardTrialFreeLawDensityStatement :=
    (show SKUpper.HardTrialCenterGeometryStatement → SKUpper.RankSlopeDensityStatement → SKUpper.HardTrialFreeLawDensityStatement from SKUpper.W.K_4_2_1_0d136c31c457.main) p245 p34
  have p327 : SKUpper.HardIncreasingLawDominationStatement :=
    (show SKUpper.HardTrialCenterGeometryStatement → SKUpper.RankSlopeDensityStatement → SKUpper.HardIncreasingLawDominationStatement from SKUpper.W.K_4_2_2_bad386a85d5a.main) p245 p34
  have p328 : SKUpper.HardTrialConstantBandCountStatement :=
    SKUpper.W.K_4_2_3_6219538875bc.main
  have p329 : SKUpper.HardTrialGeometryStatement :=
    (show SKUpper.HardTrialFreeLawDensityStatement → SKUpper.HardIncreasingLawDominationStatement → SKUpper.HardTrialConstantBandCountStatement → SKUpper.HardTrialGeometryStatement from SKUpper.hardTrialGeometry_of_deps) p255 p327 p328
  exact ⟨p329,p251⟩

end SKUpper.Route
