module
public import SX.Long.Statements.Pin
public import UReleaseFar

open Filter MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal NNReal

namespace SKSharp.Long.Proofs
noncomputable section

private theorem twoSlotPrice : SKUpper.PinnedGradientEnergyTwoSlotGradientPriceStatement := by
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
  have p111 : SKUpper.VectorKernelNativeStatement :=
    SKUpper.vectorKernelNative
  have p112 : SKUpper.ShiftedRestartSpinContinuityStatement :=
    SKUpper.shiftedRestartSpinContinuity_of_deps
  have p113 : SKUpper.JointSpinVersionStatement :=
    (show SKUpper.ShiftedRestartSpinContinuityStatement → SKUpper.JointSpinVersionStatement from SKUpper.jointSpinVersion_of_shiftedRestart) p112
  have p114 : SKUpper.SpinMomentsBracketsConditionalMomentsStatement :=
    (show SKUpper.ObservedPastIdentificationStatement → SKUpper.VectorKernelNativeStatement → SKUpper.JointSpinVersionStatement → SKUpper.SpinMomentsBracketsConditionalMomentsStatement from SKUpper.W.K_5_2_moments_befc69e85092.main) p15 p111 p113
  have p115 : SKUpper.ContactNativeStatement :=
    SKUpper.contactNative
  have p116 : SKUpper.HessianContNativeStatement :=
    SKUpper.hessianContNative
  have p117 : SKUpper.HessianFieldTimeStatement :=
    (show SKUpper.HessianContNativeStatement → SKUpper.HessianFieldTimeStatement from SKUpper.hessianFieldTime_of_native) p116
  have p118 : SKUpper.JointRestartCovarianceStatement :=
    (show SKUpper.ShiftedRestartSpinContinuityStatement → SKUpper.JointRestartCovarianceStatement from SKUpper.jointRestartCovariance_of_deps) p112
  have p119 : SKUpper.SpinCovarianceProcessStatement :=
    (show SKUpper.ShiftedRestartSpinContinuityStatement → SKUpper.JointRestartCovarianceStatement → SKUpper.SpinCovarianceProcessStatement from SKUpper.spinCovarianceProcess_of_deps) p112 p118
  have p120 : SKUpper.SpinCovarianceFixedLevelStatement :=
    (show SKUpper.VectorKernelNativeStatement → SKUpper.JointSpinVersionStatement → SKUpper.SpinCovarianceFixedLevelStatement from SKUpper.spinCovarianceFixedLevel_of_deps) p111 p113
  have p121 : SKUpper.SpinMomentsBracketsMatrixOrderStatement :=
    (show SKUpper.ContactNativeStatement → SKUpper.HessianFieldTimeStatement → SKUpper.SpinCovarianceProcessStatement → SKUpper.SpinCovarianceFixedLevelStatement → SKUpper.SpinMomentsBracketsMatrixOrderStatement from SKUpper.W.K_5_2_order_dbbdc011c622.main) p115 p117 p119 p120
  have p122 : SKUpper.SpinMomentsBracketsMeanEvolutionStatement :=
    SKUpper.spinMomentsBracketsMeanEvolution_of_base
  have p123 : SKUpper.SpinMomentsBracketsStochasticStatement :=
    (show SKUpper.ObservedPastIdentificationStatement → SKUpper.ContactNativeStatement → SKUpper.SpinMomentsBracketsMatrixOrderStatement → SKUpper.SpinMomentsBracketsConditionalMomentsStatement → SKUpper.SpinMomentsBracketsStochasticStatement from SKUpper.W.K_5_2_stochastic_b6c7aee40c99.main) p15 p115 p121 p114
  have p124 : SKUpper.SpinMomentsBracketsStatement :=
    (show SKUpper.SpinMomentsBracketsConditionalMomentsStatement → SKUpper.SpinMomentsBracketsMatrixOrderStatement → SKUpper.SpinMomentsBracketsMeanEvolutionStatement → SKUpper.SpinMomentsBracketsStochasticStatement → SKUpper.SpinMomentsBracketsStatement from SKUpper.spinMomentsBrackets_of_deps) p114 p121 p122 p123
  have p128 : SKUpper.SupportTraceSlopeStatement :=
    (show SKUpper.SpinMomentsBracketsMeanEvolutionStatement → SKUpper.SupportTraceSlopeStatement from SKUpper.W.K_II_4_slope_206324a1540e.main) p122
  have p129 : SKUpper.SupportTraceMatrixStatement :=
    (show SKUpper.SpinMomentsBracketsMatrixOrderStatement → SKUpper.SupportTraceMatrixStatement from SKUpper.W.K_II_4_trace_8eac066918e0.main) p121
  have p130 : SKUpper.SupportTraceStatement :=
    (show SKUpper.SpinMomentsBracketsStatement → SKUpper.SupportTraceSlopeStatement → SKUpper.SupportTraceMatrixStatement → SKUpper.SupportTraceStatement from SKUpper.supportTrace_of_deps) p124 p128 p129
  have p140 : SKUpper.MarkedLimitStatement :=
    SKUpper.markedLimitNative
  have p141 : SKUpper.MassSlideTracesLeftSlideTraceStatement :=
    SKUpper.massSlideTracesLeftSlideTrace_of_deps
  have p142 : SKUpper.MassSlideTracesRightSlideTraceStatement :=
    SKUpper.massSlideTracesRightSlideTrace_of_deps
  have p143 : SKUpper.MassSlidePenaltyCDFStatement :=
    SKUpper.W.K_I_5_3_e1fedcd33932.main
  have p144 : SKUpper.MassSlideFeasibleCDFStatement :=
    SKUpper.W.K_I_5_4_bbf0dffa756b.main
  have p145 : SKUpper.MassSlideObjectiveVariationStatement :=
    (show SKUpper.MassSlideTracesLeftSlideTraceStatement → SKUpper.MassSlideTracesRightSlideTraceStatement → SKUpper.MassSlidePenaltyCDFStatement → SKUpper.MassSlideFeasibleCDFStatement → SKUpper.MassSlideObjectiveVariationStatement from SKUpper.W.K_I_5_5_2c00d87c3823.main) p141 p142 p143 p144
  have p146 : SKUpper.MassSlideSupportPrimitiveStatement :=
    (show SKUpper.PenalizedAttainmentContactStatement → SKUpper.MassSlideObjectiveVariationStatement → SKUpper.MassSlideSupportPrimitiveStatement from SKUpper.W.K_I_5_6_4a04e427301a.main) p29 p145
  have p147 : SKUpper.PenalizedSlopeSupportSlopeStatement :=
    (show SKUpper.MassSlideSupportPrimitiveStatement → SKUpper.PenalizedAttainmentContactStatement → SKUpper.PenalizedSlopeSupportSlopeStatement from SKUpper.penalizedSlopeSupportSlope_of_deps) p146 p29
  have p148 : SKUpper.UnaryPlantedCenteredPairingV2Statement :=
    (show SKUpper.MarkedLimitStatement → SKUpper.UnaryPlantedCenteredPairingV2Statement from SKUpper.W.K_II_10_1_centeredPairingV2_733345f666e5.main) p140
  have p149 : SKUpper.PinnedGradientEnergyUnaryGradientPriceStatement :=
    (show SKUpper.SupportTraceStatement → SKUpper.MarkedLimitStatement → SKUpper.PenalizedSlopeSupportSlopeStatement → SKUpper.UnaryPlantedCenteredPairingV2Statement → SKUpper.PinnedGradientEnergyUnaryGradientPriceStatement from SKUpper.unaryPlantedGradientPrice_of_centeredPairingV2) p130 p140 p147 p148
  have p150 : SKUpper.FinitePinnedPosteriorLiftedFinitePosteriorStatement :=
    SKUpper.finitePinnedPosteriorLiftedFinitePosterior_of_deps
  have p151 : SKUpper.FinitePinnedPosteriorBlockHessianCutoffStatement :=
    (show SKUpper.FinitePinnedPosteriorLiftedFinitePosteriorStatement → SKUpper.FinitePinnedPosteriorBlockHessianCutoffStatement from SKUpper.finitePinnedPosteriorBlockHessianCutoff_of_deps) p150
  have p152 : SKUpper.FinitePinnedPosteriorStatement :=
    (show SKUpper.FinitePinnedPosteriorLiftedFinitePosteriorStatement → SKUpper.FinitePinnedPosteriorBlockHessianCutoffStatement → SKUpper.FinitePinnedPosteriorStatement from SKUpper.finitePinnedPosterior_of_deps) p150 p151
  exact (show SKUpper.SupportTraceStatement → SKUpper.FinitePinnedPosteriorStatement → SKUpper.MarkedLimitStatement → SKUpper.PinnedGradientEnergyUnaryGradientPriceStatement → SKUpper.PinnedGradientEnergyTwoSlotGradientPriceStatement from SKUpper.pinnedGradientEnergyTwoSlotGradientPrice_of_deps) p130 p152 p140 p149

private theorem signed_readout {X : Type} [MeasurableSpace X]
    (η : Measure X) [IsFiniteMeasure η] :
    η.toSignedMeasure.totalVariation = η ∧
      ∀ g : X → ℝ, signedIntegral η.toSignedMeasure g = ∫ x, g x ∂η := by
  let J : JordanDecomposition X := ⟨η, 0, Measure.MutuallySingular.zero_right⟩
  have h : η.toSignedMeasure = J.toSignedMeasure := by
    simp [J, JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_zero]
  have hJ := SignedMeasure.toJordanDecomposition_eq h
  refine ⟨?_, fun g => ?_⟩
  · rw [SignedMeasure.totalVariation, hJ]; exact add_zero η
  · rw [signedIntegral, hJ]; simp [J]

private theorem integral_completion_of_measurable {α : Type*} [MeasurableSpace α]
    {P : Measure α} {f : α → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂P.completion = ∫ x, f x ∂P := by
  let π : NullMeasurableSpace α P → α := id
  have hπ : Measurable π := fun _ hs => hs.nullMeasurableSet
  have hmap : P.completion.map π = P :=
    Measure.ext fun _ hs => (Measure.map_apply hπ hs).trans rfl
  have h := integral_map (μ := P.completion) hπ.aemeasurable hf.aestronglyMeasurable
  rw [hmap] at h
  exact h.symm

private theorem measurable_pinArg (D : Trial) :
    Measurable (fun v : Level × Sample D => plantedPinArgument D v.1 v.2) := by
  have hScore : Measurable (fun v : Level × Sample D => spinScore D v.1 v.2) :=
    measurable_uncurry_vectorMeasureOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hMean : Measurable (expectedSelfOverlap D) :=
    (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable
  exact (hScore.const_mul 2).sub (hMean.comp measurable_fst)

private theorem abs_pinArg_le (D : Trial) (q : Level) (z : Sample D) :
    |plantedPinArgument D q z| ≤ 4 := by
  have hScore : |spinScore D q z| ≤ 3 / 2 :=
    vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have hMean : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hMean.1]
  linarith [hMean.2]

private def pinG (D : Trial) (f : LongTest) (p : LongList) (s : Sample D) : ℝ :=
  f p (plantedPinArgument D p.2 s) (plantedPinArgument D p.1 s)

private def pinM (D : Trial) (f : LongTest) (p : LongList) : ℝ :=
  ∫ w, pinG D f p w ∂physicalLaw D

private def pinX (D : Trial) (f : LongTest) (χ : Measure LongList) (s : Sample D) : ℝ :=
  ∫ p, (pinG D f p s - pinM D f p) ∂χ

private theorem pinG_measurable (D : Trial) (f : LongTest)
    (hm : Measurable (fun u : LongList × ℝ × ℝ => f u.1 u.2.1 u.2.2)) :
    Measurable (fun u : LongList × Sample D => pinG D f u.1 u.2) := by
  have h1 : Measurable (fun u : LongList × Sample D => u.1.1) :=
    measurable_fst.comp measurable_fst
  have h2 : Measurable (fun u : LongList × Sample D => u.1.2) :=
    measurable_snd.comp measurable_fst
  have h4 : Measurable (fun u : LongList × Sample D => u.2) := measurable_snd
  have h0 : Measurable (fun u : LongList × Sample D => u.1) := measurable_fst
  have hA : Measurable (fun u : LongList × Sample D => plantedPinArgument D u.1.2 u.2) := by
    have h := (measurable_pinArg D).comp (h2.prodMk h4)
    exact h
  have hB : Measurable (fun u : LongList × Sample D => plantedPinArgument D u.1.1 u.2) := by
    have h := (measurable_pinArg D).comp (h1.prodMk h4)
    exact h
  have hC := hm.comp (h0.prodMk (hA.prodMk hB))
  show Measurable (fun u : LongList × Sample D =>
    f u.1 (plantedPinArgument D u.1.2 u.2) (plantedPinArgument D u.1.1 u.2))
  exact hC

private theorem pinG_abs_le (D : Trial) (f : LongTest) {L : ℝ} (hz : ∀ z, f z 0 0 = 0)
    (hlip : ∀ z x y x' y', |f z x y - f z x' y'| ≤ L * (|x - x'| + |y - y'|)) (hL : 0 ≤ L)
    (p : LongList) (s : Sample D) : |pinG D f p s| ≤ 8 * L := by
  have h := hlip p (plantedPinArgument D p.2 s) (plantedPinArgument D p.1 s) 0 0
  simp only [hz p, sub_zero] at h
  have hx := abs_pinArg_le D p.1 s
  have hy := abs_pinArg_le D p.2 s
  calc |pinG D f p s| = |f p (plantedPinArgument D p.2 s) (plantedPinArgument D p.1 s)| := rfl
    _ ≤ L * (|plantedPinArgument D p.2 s| + |plantedPinArgument D p.1 s|) := h
    _ ≤ L * (4 + 4) := mul_le_mul_of_nonneg_left (add_le_add hy hx) hL
    _ = 8 * L := by ring

private theorem pinM_measurable (D : Trial) (f : LongTest)
    (hG : Measurable (fun u : LongList × Sample D => pinG D f u.1 u.2)) :
    Measurable (pinM D f) :=
  (hG.stronglyMeasurable.integral_prod_right' (ν := physicalLaw D)).measurable

private theorem pinX_measurable (D : Trial) (f : LongTest) (χ : Measure LongList)
    [IsFiniteMeasure χ]
    (hG : Measurable (fun u : LongList × Sample D => pinG D f u.1 u.2)) :
    Measurable (pinX D f χ) := by
  have hM := pinM_measurable D f hG
  have hH : Measurable (fun u : LongList × Sample D => pinG D f u.1 u.2 - pinM D f u.1) :=
    hG.sub (hM.comp measurable_fst)
  exact (hH.stronglyMeasurable.integral_prod_left' (μ := χ)).measurable

private theorem pinM_abs_le (D : Trial) (f : LongTest) {L : ℝ} (hz : ∀ z, f z 0 0 = 0)
    (hlip : ∀ z x y x' y', |f z x y - f z x' y'| ≤ L * (|x - x'| + |y - y'|)) (hL : 0 ≤ L)
    (p : LongList) : |pinM D f p| ≤ 8 * L := by
  have h := norm_integral_le_of_norm_le_const (μ := physicalLaw D) (C := 8 * L)
    (f := fun w => pinG D f p w)
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]
      exact pinG_abs_le D f hz hlip hL p w)
  simpa [pinM, Real.norm_eq_abs] using h

private theorem pinX_abs_le (D : Trial) (f : LongTest) {L : ℝ} (hz : ∀ z, f z 0 0 = 0)
    (hlip : ∀ z x y x' y', |f z x y - f z x' y'| ≤ L * (|x - x'| + |y - y'|)) (hL : 0 ≤ L)
    (χ : Measure LongList) [IsFiniteMeasure χ] (s : Sample D) :
    |pinX D f χ s| ≤ 16 * L * χ.real univ := by
  have h := norm_integral_le_of_norm_le_const (μ := χ) (C := 16 * L)
    (f := fun p => pinG D f p s - pinM D f p)
    (ae_of_all _ fun p => by
      show ‖pinG D f p s - pinM D f p‖ ≤ 16 * L
      rw [Real.norm_eq_abs]
      have h1 := pinG_abs_le D f hz hlip hL p s
      have h2 := pinM_abs_le D f hz hlip hL p
      have h3 := abs_sub (pinG D f p s) (pinM D f p)
      linarith)
  simpa [pinX, Real.norm_eq_abs] using h

private theorem measurable_coe_path (D : Trial) :
    Measurable (fun ω : Path.Point D => (show Sample D from ω)) :=
  fun _ hs => hs.nullMeasurableSet

public theorem Gradient : SKSharp.Long.GradientStatement := by
  intro D i t h χ hχ L f hf hd
  obtain ⟨hdL, -, -⟩ := hd
  obtain ⟨hN, -, hρ, -⟩ := h.moment
  have : IsFiniteMeasure χ := hχ.finite
  have hm : Measurable (fun u : LongList × ℝ × ℝ => f u.1 u.2.1 u.2.2) := hf.meas
  have hlip := hf.lip
  have hz := hf.anchor
  have hL : 0 ≤ L := hf.pos
  have hG := pinG_measurable D f hm

  have hGz : ∀ z : LongList, Measurable (fun s : Sample D => pinG D f z s) :=
    fun z => hG.comp (measurable_const.prodMk measurable_id)
  have hmean : ∀ z : LongList,
      ∫ u : Path.Point D, pinG D f z (show Sample D from u) ∂Path.law D = pinM D f z :=
    fun z => integral_completion_of_measurable (hGz z)
  have hsc : ∀ (z : LongList) (ω : Path.Point D),
      scoreTest D f z ω = pinG D f z (show Sample D from ω) - pinM D f z := by
    intro z ω
    rw [← hmean z]
    rfl
  have havg : ∀ ω : Path.Point D,
      average χ (scoreTest D f) ω = pinX D f χ (show Sample D from ω) := by
    intro ω
    unfold average pinX
    exact integral_congr_ae (ae_of_all _ fun z => hsc z ω)

  have hXp : Measurable (fun ω : Path.Point D => pinX D f χ (show Sample D from ω)) :=
    (pinX_measurable D f χ hG).comp (measurable_coe_path D)
  have hMem : MemLp (fun ω : Path.Point D => pinX D f χ (show Sample D from ω)) 2 (Path.law D) :=
    MemLp.of_bound hXp.aestronglyMeasurable (16 * L * χ.real univ)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact pinX_abs_le D f hz hlip hL χ _)
  have hInt : Integrable (fun ω : Path.Point D => average χ (scoreTest D f) ω ^ 2) (Path.law D) := by
    simp only [havg]
    exact hMem.integrable_sq
  have hLHS : ∫ ω : Path.Point D, average χ (scoreTest D f) ω ^ 2 ∂Path.law D
      = ∫ z, pinX D f χ z ^ 2 ∂physicalLaw D := by
    simp only [havg]
    exact integral_completion_of_measurable (f := fun s => pinX D f χ s ^ 2)
      ((pinX_measurable D f χ hG).pow_const 2)

  have hvar : χ.toSignedMeasure.totalVariation = χ := (signed_readout χ).1
  have hΨA : AnchoredPinTest χ.toSignedMeasure.totalVariation ⟨L, hL⟩
      (fun u : LongList × (ℝ × ℝ) => f u.1 u.2.2 u.2.1) := by
    rw [hvar]
    have hsec : ∀ a b : ℝ, Measurable (fun q : LongList => f q a b) := fun a b =>
      hm.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
    refine ⟨fun q y => ?_, fun q x => ?_, fun x y => ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x x' => ?_
      have h := hlip q y x y x'
      simp only [Real.dist_eq, sub_self, abs_zero, zero_add] at h ⊢
      exact h
    · refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      have h := hlip q y x y' x
      simp only [Real.dist_eq, sub_self, abs_zero, add_zero] at h ⊢
      exact h
    · exact ((hsec (y : ℝ) (x : ℝ)).sub (hsec 0 0)).aemeasurable
  have hslots : ∀ slot ∈ ([Prod.fst, Prod.snd] : List (LongList → Level)),
      Measurable slot ∧ (χ.toSignedMeasure.totalVariation.map slot) ≪ freeMeasure D := by
    intro slot hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨measurable_fst, by
        rw [hvar]; exact Measure.absolutelyContinuous_of_le (hχ.fst.trans Measure.restrict_le_self)⟩
    · exact ⟨measurable_snd, by
        rw [hvar]; exact Measure.absolutelyContinuous_of_le (hχ.snd.trans Measure.restrict_le_self)⟩
  have hLp : MemLp (fun q : Level =>
      ((([Prod.fst, Prod.snd] : List (LongList → Level)).map
        (fun slot => ((χ.toSignedMeasure.totalVariation.map slot).rnDeriv (freeMeasure D) q).toReal)).sum))
      2 (freeMeasure D) := by
    rw [hvar]
    convert hdL using 1
    funext q
    simp [density]
  obtain ⟨Ψ₀, -, -, -, hΨ₀eq, hLet⟩ :=
    twoSlotPrice D hN hρ χ.toSignedMeasure ⟨L, hL⟩
      (fun u : LongList × (ℝ × ℝ) => f u.1 u.2.2 u.2.1) hΨA hslots hLp
  rw [hvar] at hΨ₀eq
  have hA : ∀ᵐ q ∂χ, ∀ w : Sample D,
      Ψ₀ (q, (plantedPinArgument D q.1 w, plantedPinArgument D q.2 w)) = pinG D f q w := by
    filter_upwards [hΨ₀eq] with q hq
    intro w
    rw [hq]
    simp only [hz q, sub_zero]
    rfl
  have hX : ∀ z : Sample D,
      signedIntegral χ.toSignedMeasure (fun p =>
        Ψ₀ (p, (plantedPinArgument D p.1 z, plantedPinArgument D p.2 z)) -
          ∫ w, Ψ₀ (p, (plantedPinArgument D p.1 w, plantedPinArgument D p.2 w)) ∂physicalLaw D)
        = pinX D f χ z := by
    intro z
    rw [(signed_readout χ).2]
    unfold pinX
    refine integral_congr_ae ?_
    filter_upwards [hA] with q hq
    simp only [hq, pinM]
  have hWant : Sq D (average χ (scoreTest D f)) (traceCost D χ L) := by
    unfold Sq
    refine ⟨hInt, ?_⟩
    rw [hLHS]
    refine le_trans (le_of_eq ?_) (hLet.1.trans (le_of_eq ?_))
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show pinX D f χ z ^ 2 = (signedIntegral χ.toSignedMeasure (fun p =>
        Ψ₀ (p, (plantedPinArgument D p.1 z, plantedPinArgument D p.2 z)) -
          ∫ w, Ψ₀ (p, (plantedPinArgument D p.1 w, plantedPinArgument D p.2 w))
            ∂physicalLaw D)) ^ 2
      rw [hX z]
    · unfold traceCost
      simp only [hvar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        density]
      rfl
  exact hWant

end
end SKSharp.Long.Proofs
