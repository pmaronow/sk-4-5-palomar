module
public import UActualWidth
public import SKPortable.W.K_rank_ordered_window_support_e3eb7074bd85.Main
public import SKPortable.W.K_rank_window_law_20897b69327e.Main
public import SKUpper.Assemblies.I.ObservedPastIdentification
public import SKUpper.Assemblies.II.BandThermalTraceLogSquared
public import SKUpper.Assemblies.II.OrderedWindowBridge
public import SKUpper.Assemblies.II.RestrictedWindows
public import SKUpper.Assemblies.II.SpinCovarianceFixedLevel
public import SKUpper.Assemblies.II.SpinCovarianceProcess
public import SKUpper.Assemblies.II.SpinMeanEvolution
public import SKUpper.Assemblies.II.SpinMomentsBrackets
public import SKUpper.Assemblies.II.SupportTrace
public import SKUpper.Assemblies.III.RestrictedRanks
public import SKUpper.Assemblies.Native
public import SKUpper.Assemblies.V.OrderedWindowIdentityCompleteV2
public import SKUpper.Joint.RowDictionary
public import SKUpper.Joint.ScoreUnits
public import SKUpper.W.K_5_2_moments_befc69e85092.Main
public import SKUpper.W.K_5_2_order_dbbdc011c622.Main
public import SKUpper.W.K_5_2_stochastic_b6c7aee40c99.Main
public import SKUpper.W.K_5_3a_2_2aefdca65d8a.Main
public import SKUpper.W.K_5_3b_identity_d91ccbd75716.Main
public import SKUpper.W.K_5_3b_logSquared_fa7a93808767.Main
public import SKUpper.W.K_5_3c_marginals_bd8a030d69d3.Main
public import SKUpper.W.K_5_4b_a37b45872c3e.Main
public import SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.Main
public import SKUpper.W.K_5_5a_tail_91fa851576dd.Main
public import SKUpper.W.K_5_5b_49f42c68d4e7.Main
public import SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
public import SKUpper.W.K_II_4_slope_206324a1540e.Main
public import SKUpper.W.K_II_4_trace_8eac066918e0.Main
public import SKUpper.W.K_II_5_03832efcfb45.Main
public import SKUpper.W.K_II_6_density_578e58c936d7.Main
public import SKUpper.W.K_II_6_energy_d65aaef2c21e.Main
public import SKUpper.W.K_II_6_ranks_57104d6a85be.Main
public import SKUpper.W.K_II_7_a5e4ffee3187.Main
public import SKUpper.W.K_I_6_1_e4b3e22a8e47.Main
public import SKUpper.W.K_I_6_2_e6b606c2bf5a.Main
public import SKUpper.W.K_I_6_3_1f87a26231da.Main
public import SKUpper.W.K_S_RestrictedRankStatement_1_57903218cc5a.Main
public import SKUpper.W.K_S_RestrictedRankStatement_2_96b1bf429eed.Main
public import SKUpper.W.K_S_SpinCovarianceProcessStatement_1_fe0c2b5bdc95.Main

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section

structure ClosedMomentInputs : Prop where
  thermal : BandThermalTraceStatement
  cube : IntegratedCubeStatement
  fourth : IntegratedFourthFullStatement

theorem closedMomentInputs : ClosedMomentInputs := by
  have p12 : SKUpper.ObservedPastIdentificationObservationInversionStatement :=
    SKUpper.observedPastIdentificationObservationInversion_of_deps
  have p13 : SKUpper.ObservedPastIdentificationUsualPastTransferStatement :=
    SKUpper.observedPastIdentificationUsualPastTransfer_of_deps
  have p14 : SKUpper.ObservedPastIdentificationConditionalVersionStatement :=
    (show SKUpper.ObservedPastIdentificationObservationInversionStatement → SKUpper.ObservedPastIdentificationConditionalVersionStatement from SKUpper.W.K_I_6_3_1f87a26231da.main) p12
  have p15 : SKUpper.ObservedPastIdentificationStatement :=
    (show SKUpper.ObservedPastIdentificationObservationInversionStatement → SKUpper.ObservedPastIdentificationUsualPastTransferStatement → SKUpper.ObservedPastIdentificationConditionalVersionStatement → SKUpper.ObservedPastIdentificationStatement from SKUpper.observedPastIdentification_of_deps) p12 p13 p14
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
  have p126 : SKUpper.VectorLawNativeStatement :=
    SKUpper.vectorLawNative
  have p128 : SKUpper.SupportTraceSlopeStatement :=
    (show SKUpper.SpinMomentsBracketsMeanEvolutionStatement → SKUpper.SupportTraceSlopeStatement from SKUpper.W.K_II_4_slope_206324a1540e.main) p122
  have p129 : SKUpper.SupportTraceMatrixStatement :=
    (show SKUpper.SpinMomentsBracketsMatrixOrderStatement → SKUpper.SupportTraceMatrixStatement from SKUpper.W.K_II_4_trace_8eac066918e0.main) p121
  have p130 : SKUpper.SupportTraceStatement :=
    (show SKUpper.SpinMomentsBracketsStatement → SKUpper.SupportTraceSlopeStatement → SKUpper.SupportTraceMatrixStatement → SKUpper.SupportTraceStatement from SKUpper.supportTrace_of_deps) p124 p128 p129
  have p131 : SKUpper.PlantedLimitNativeStatement :=
    SKUpper.plantedLimitNative
  have p132 : SKUpper.ScoreUnitsStatement :=
    SKUpper.scoreUnits_of_native
  have p133 : SKUpper.WeightedPlantedVarianceContinuumWeightedEnergyStatement :=
    (show SKUpper.SpinMomentsBracketsStatement → SKUpper.SupportTraceStatement → SKUpper.PlantedLimitNativeStatement → SKUpper.ScoreUnitsStatement → SKUpper.WeightedPlantedVarianceContinuumWeightedEnergyStatement from SKUpper.weightedPlantedVarianceContinuumWeightedEnergy_of_deps) p124 p130 p131 p132
  have p135 : SKUpper.DirectionNativeStatement :=
    SKUpper.directionNative
  have p136 : SKUpper.EarlierDirectionCovarianceStatement :=
    (show SKUpper.SpinMomentsBracketsStatement → SKUpper.DirectionNativeStatement → SKUpper.ObservedPastIdentificationStatement → SKUpper.EarlierDirectionCovarianceStatement from SKUpper.earlierDirectionCovariance_of_deps) p124 p135 p15
  have p137 : SKUpper.BandThermalTraceIdentityStatement :=
    (show SKUpper.SpinMomentsBracketsStatement → SKUpper.ScoreUnitsStatement → SKUpper.BandThermalTraceIdentityStatement from SKUpper.W.K_5_3b_identity_d91ccbd75716.main) p124 p132
  have p138 : SKUpper.BandThermalTraceLogSquaredStatement :=
    (show SKUpper.SpinMomentsBracketsStatement → SKUpper.SupportTraceStatement → SKUpper.WeightedPlantedVarianceContinuumWeightedEnergyStatement → SKUpper.EarlierDirectionCovarianceStatement → SKUpper.BandThermalTraceIdentityStatement → SKUpper.BandThermalTraceLogSquaredOfDepsStatement from SKUpper.W.K_5_3b_logSquared_fa7a93808767.main) p124 p130 p133 p136 p137 p124 p130 p133 p136 p137
  have p139 : SKUpper.BandThermalTraceStatement :=
    (show SKUpper.BandThermalTraceLogSquaredStatement → SKUpper.BandThermalTraceStatement from SKUpper.bandThermalTrace_of_logSquared) p138
  have p258 : SKUpper.QuantileBorelAndPushforwardStatement :=
    SKUpper.quantileBorelAndPushforward_of_deps
  have p259 : SKUpper.RankSliceProbabilityStatement :=
    SKUpper.rankSliceProbability_of_deps
  have p260 : SKUpper.RestrictedRankStatement :=
    (show SKUpper.QuantileBorelAndPushforwardStatement → SKUpper.RankSliceProbabilityStatement → SKUpper.RestrictedRankStatement from SKUpper.restrictedRank_of_deps) p258 p259
  have p261 : SKPortable.RankWindowLawStatement :=
    SKPortable.W.K_rank_window_law_20897b69327e.main
  have p262 : SKUpper.PortableIIRankWindowLawStatement :=
    (show SKPortable.RankWindowLawStatement → SKUpper.PortableIIRankWindowLawStatement from id) p261
  have p263 : SKPortable.OrderedRankWindowSupportStatement :=
    SKPortable.W.K_rank_ordered_window_support_e3eb7074bd85.main
  have p264 : SKUpper.PortableIIOrderedRankWindowSupportStatement :=
    (show SKPortable.OrderedRankWindowSupportStatement → SKUpper.PortableIIOrderedRankWindowSupportStatement from id) p263
  have p265 : SKUpper.RestrictedWindowRanksStatement :=
    (show SKUpper.RestrictedRankStatement → SKUpper.PortableIIRankWindowLawStatement → SKUpper.PortableIIOrderedRankWindowSupportStatement → SKUpper.RestrictedWindowRanksOfDepsStatement from SKUpper.W.K_II_6_ranks_57104d6a85be.main) p260 p262 p264 p260
  have p266 : SKUpper.RestrictedWindowDensityStatement :=
    SKUpper.W.K_II_6_density_578e58c936d7.main
  have p267 : SKUpper.ProjectedWindowEnergyStatement :=
    (show SKUpper.WeightedPlantedVarianceContinuumWeightedEnergyStatement → SKUpper.RestrictedWindowDensityStatement → SKUpper.ProjectedWindowEnergyOfDepsStatement from SKUpper.W.K_II_6_energy_d65aaef2c21e.main) p133 p266 p133 p266
  have p268 : SKUpper.OrderedWindowIdentityStatement :=
    (show SKUpper.SpinMomentsBracketsStatement → SKUpper.OrderedWindowIdentityStatement from SKUpper.orderedWindowIdentityCompleteV2_of_spinMomentsBrackets) p124
  have p269 : SKUpper.FixedOrderedWindowComparisonsStatement :=
    (show SKUpper.OrderedWindowIdentityStatement → SKUpper.FixedOrderedWindowComparisonsStatement from SKUpper.fixedOrderedWindowComparisons_of_orderedWindowIdentity) p268
  have p270 : SKUpper.RestrictedWindowsStatement :=
    (show SKUpper.RestrictedWindowRanksStatement → SKUpper.RestrictedWindowDensityStatement → SKUpper.ProjectedWindowEnergyStatement → SKUpper.FixedOrderedWindowComparisonsStatement → SKUpper.RestrictedWindowsStatement from SKUpper.restrictedWindows_of_deps) p265 p266 p267 p269
  have p271 : SKUpper.MeanBinTailsStatement :=
    (show SKUpper.RestrictedWindowsStatement → SKUpper.MeanBinTailsOfDepsStatement from SKUpper.meanBinTails_of_deps) p270 p270
  have p272 : SKUpper.SupportedPairWindowsStatement :=
    (show SKUpper.SupportTraceStatement → SKUpper.FixedOrderedWindowComparisonsStatement → SKUpper.ProjectedWindowEnergyStatement → SKUpper.SupportedPairWindowsOfDepsStatement from SKUpper.supportedPairWindows_of_deps) p130 p269 p267 p130 p269 p267
  have p273 : SKUpper.MomentForkMarginalsStatement :=
    (show SKUpper.SpinMomentsBracketsStatement → SKUpper.VectorLawNativeStatement → SKUpper.MomentForkMarginalsStatement from SKUpper.W.K_5_3c_marginals_bd8a030d69d3.main) p124 p126
  have p274 : SKUpper.MomentForkEntranceReceiptStatement :=
    (show SKUpper.SpinMomentsBracketsStatement → SKUpper.MomentForkEntranceReceiptOfDepsStatement from SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.main) p124 p124
  have p275 : SKUpper.HighTailStatement :=
    (show SKUpper.SupportTraceStatement → SKUpper.EarlierDirectionCovarianceStatement → SKUpper.SupportedPairWindowsStatement → SKUpper.MomentForkMarginalsStatement → SKUpper.MomentForkEntranceReceiptStatement → SKUpper.HighTailWithEntranceOfDepsStatement from SKUpper.W.K_5_5a_tail_91fa851576dd.main) p130 p136 p272 p273 p274 p130 p136 p272 p273 p274
  have p276 : SKUpper.IntegratedCubeStatement :=
    (show SKUpper.BandThermalTraceStatement → SKUpper.MeanBinTailsStatement → SKUpper.HighTailStatement → SKUpper.SupportTraceStatement → SKUpper.IntegratedCubeOfDepsStatement from SKUpper.integratedCube_of_deps) p139 p271 p275 p130 p139 p271 p275 p130
  have p277 : SKUpper.IntegratedFourthFullStatement :=
    (show SKUpper.HighTailStatement → SKUpper.IntegratedCubeStatement → SKUpper.IntegratedFourthFullOfDepsStatement from SKUpper.W.K_5_5c_full_f3c214a9c3e0.main) p275 p276 p275 p276
  exact ⟨p139,p276,p277⟩

theorem trialCenterMoments {β : ℝ} (hβ : 1 < β) :
    ∃ W K B C₃ C₄ : ℝ, 1 ≤ W ∧ 1 ≤ K ∧ 0 < B ∧ 0 < C₃ ∧ 0 < C₄ ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
        ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
        ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
          let D := atProfile O μ
          let Δ := W*pressureWidth D
          let M := clockMass D.N D.β D.ρ
          MomentComparison D K Δ ∧ Δ^2/D.s ≤ B ∧
          ∀ test : MomentTest,
            (∀ j : ℕ,
              (∫ q in cdfBand D j, momentPower D q test 3 ∂freeMeasure D) ≤
                C₃ * logSize n ^ C₃ * (1 + Δ / bandValue D.s j) / M) ∧
            (∫ q, momentPower D q test 4 ∂freeMeasure D) ≤ C₄ * logSize n ^ C₄ / M := by
  obtain ⟨W,K,hW,hK,hCDF⟩ := trialCenterCDFEnvelope hβ
  obtain ⟨B₀,hB₀,hFloor⟩ := pressureWidth_sq_over_floor hβ
  let B := W^2*B₀
  have hB : 0 < B := mul_pos (sq_pos_of_pos (zero_lt_one.trans_le hW)) hB₀
  have hβ0 := zero_lt_one.trans hβ
  obtain ⟨C₃,h₃,hCube⟩ := closedMomentInputs.cube β K hβ0 hK
  obtain ⟨C₄,h₄,hFourth⟩ := closedMomentInputs.fourth β K B hβ0 hK hB
  refine ⟨W,K,B,C₃,C₄,hW,hK,hB,h₃,h₄,?_⟩
  filter_upwards [hFloor,eventually_ge_atTop 2] with n hFloor hn
  intro ρ hρ hρ₁ O hNode hOrd μ hPen
  let D := atProfile O μ
  let Δ := W*pressureWidth D
  have hN : D.N = n := hNode.1
  have hDβ : D.β = β := hNode.2.1
  have hMoment : MomentTrial D :=
    ⟨hN.symm ▸ hn,hDβ.symm ▸ hβ,hPen.1,(native.slope.1 D (trialCenter O) hPen).2⟩
  obtain ⟨hΔ,hCDFs⟩ := hCDF n hn ρ hρ hρ₁ O hNode hOrd μ hPen
  have hComp : MomentComparison D K Δ :=
    ⟨hMoment,hN.symm ▸ hΔ,fun q => hCDFs.1 q q.property⟩
  have hBound : Δ^2/D.s ≤ B := by
    dsimp [Δ,B]
    rw [mul_pow,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hFloor ρ hρ (hρ₁.trans_lt (by norm_num)) O hNode hOrd μ hPen)
      (sq_nonneg W)
  have hL : 1 ≤ logSize D.N := le_add_of_nonneg_right
    (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) D.N]))
  have hBLog := hBound.trans (le_mul_of_one_le_right hB.le (Real.one_le_rpow hL hB.le))
  refine ⟨hComp,hBound,?_⟩
  intro test
  have hc := (hCube D hDβ Δ hComp test).1
  have hf := hFourth D hDβ Δ hComp hBLog test
  rw [← hN]
  exact ⟨hc,hf⟩

end
end SKSharp
