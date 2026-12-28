module
public import SKUpper.Native.Interpolation
public import SKUpper.Native.Moments
public import SKUpper.Native.Scalar
public import SKUpper.Native.Cavity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

theorem pressureNative : PressureNativeStatement :=
  ⟨@SKMeanBias.pressure_eq_original,
    @SKMeanBias.parisiLimit_eq_variational,
    @SKMeanBias.finiteBias_eq_original,
    @SKMeanBias.thermodynamic_limit,
    @Paper.physicalParisiFormula⟩

theorem endOldNative : EndOldNativeStatement :=
  ⟨@QuantitativePaper.vectorMeasureFunctional_one,
    @QuantitativePaper.vectorMeasureFunctional_of_ne⟩

theorem endScalarNative : EndScalarNativeStatement :=
  ⟨@QuantitativePaper.vectorMeasureFunctional_zero,
    @QuantitativePaper.mem_scalarFloor_iff⟩

theorem completeNative : CompleteNativeStatement :=
  @QuantitativePaper.completedFractionalPressure_eq

theorem derivativeNative : DerivativeNativeStatement :=
  @QuantitativePaper.hasDerivAt_vectorMeasureFunctional_interpolation

theorem envelopeNative : EnvelopeNativeStatement :=
  ⟨@QuantitativePaper.interpolation_envelope,
    @QuantitativePaper.vectorMeasureFunctional_interpolation_lipschitz,
    @QuantitativePaper.vectorInterpolationDefect_bounds⟩

theorem minNative : MinNativeStatement :=
  ⟨@QuantitativePaper.exists_vectorMeasure_minimizer,
    @QuantitativePaper.continuous_vectorMeasureFunctional⟩

theorem floorNative : FloorNativeStatement :=
  ⟨@QuantitativeFollowup.foundation_scalar_trial_constants,
    @QuantitativeFollowup.scalarClippedTrialMeasure_cdf⟩

theorem midpointNative : MidpointNativeStatement :=
  ⟨@QuantitativeFollowup.convexOn_normalizedEnergyMoment,
    @QuantitativePaper.normalizedEnergyMoment_zero,
    @QuantitativePaper.normalizedEnergyMoment_of_ne⟩

theorem signNative : SignNativeStatement :=
  ⟨@QuantitativePaper.energyMeanDeficit_nonneg,
    @QuantitativeFollowup.foundation_mean_bias⟩

theorem unitsNative : UnitsNativeStatement :=
  ⟨@QuantitativePaper.energyMeanDeficit_eq_pressure_gap,
    @QuantitativePaper.energyComparisonError_eq_fractional_gap,
    @QuantitativePaper.completedEnergyLaplace_eq_original⟩

theorem vectorPotentialNative : VectorPotentialNativeStatement :=
  ⟨@QuantitativePaper.tendsto_vectorDyadicPotential,
    @QuantitativePaper.tendsto_vectorDyadicTailPotential,
    @QuantitativePaper.tendsto_vectorDyadicTailGradient,
    @QuantitativePaper.vectorDyadicTailGradient_eq_gradient,
    @QuantitativePaper.vectorMeasureFunctional_CDFDistance_abs_sub_le,
    @Paper.parisiGridSchemeOverlap_one,
    @Paper.tendsto_parisiCDFDistance_grid⟩

theorem vectorLawNative : VectorLawNativeStatement :=
  ⟨@QuantitativePaper.vectorMeasureState_equation,
    @QuantitativePaper.vectorMeasureDisorderTilt_probability,
    @QuantitativePaper.vectorMeasureSpinPathLaw_probability⟩

theorem vectorKernelNative : VectorKernelNativeStatement :=
  ⟨@QuantitativePaper.vectorConditionalTerminalSpinKernel_condExp,
    @QuantitativePaper.vectorConditionalTerminalSpinKernel_first_moment,
    @QuantitativePaper.vectorConditionalTerminalSpinKernel_second_moment⟩

theorem contactNative : ContactNativeStatement :=
  @QuantitativeFollowup.foundation_martingale_contact

theorem hessianContNative : HessianContNativeStatement :=
  ⟨@QuantitativePaper.continuous_vectorMeasureHessian,
    @QuantitativePaper.continuous_vectorMeasureSpinMean_path⟩

theorem freeRankNative : FreeRankNativeStatement :=
  ⟨@QuantitativeFollowup.parisiFreeQuantile_printed_inf,
    @QuantitativeFollowup.parisiFreeQuantile_printed_open_map,
    @QuantitativeFollowup.parisiFreeQuantile_printed_cumulative,
    @QuantitativeFollowup.root_add_parisiFreeMeasure,
    @QuantitativeFollowup.parisiFreeMeasure_eq_sub,
    @QuantitativeFollowup.parisiFreeMeasure_cdf,
    @QuantitativeFollowup.parisiFreeMeasure_univ⟩

theorem decompNative : DecompNativeStatement :=
  ⟨@QuantitativeFollowup.foundation_overlap_decomposition,
    @QuantitativePaper.vectorConditionalReplicaDefect_decomposition⟩

theorem windowVarNative : WindowVarNativeStatement :=
  @HexagonPaper.vector_quantile_interval_variance_128

theorem traceFloorNative : TraceFloorNativeStatement :=
  @QuantitativePaper.vector_free_trace_floor_bound

theorem longitudinalNative : LongitudinalNativeStatement :=
  @HexagonPaper.mean_direction_covariance_341

theorem directionNative : DirectionNativeStatement :=
  @QuantitativeFollowup.directional_covariance_decay

theorem incrementNative : IncrementNativeStatement :=
  @QuantitativeFollowup.vector_mean_increment_towards_support_full

theorem scoreNative : ScoreNativeStatement :=
  @QuantitativePaper.vectorMeasureOverlapScore_bound

theorem pinBLNative.{u} : PinBLNativeStatement.{u} := by
  intro ι _ _ V f _ hV hf r A₁ A₂ B₀ B₁ B₂ Kf hr hcoercive hfb ha₁ ha₂ hb₀ hb₁ hb₂
  exact QuantitativeFollowup.posterior_brascamp_lieb_canonical_of_jet_bounds_finite
    V f hV hf r A₁ A₂ B₀ B₁ B₂ Kf hr hcoercive hfb ha₁ ha₂ hb₀ hb₁ hb₂

theorem plantedFiniteNative : PlantedFiniteNativeStatement :=
  @QuantitativePaper.vectorJoint_weightedOverlap_variance_le_integrated_covariance

theorem plantedLimitNative : PlantedLimitNativeStatement :=
  ⟨@QuantitativePaper.vectorMeasureWeightedOverlapScore_variance_le_energy,
    @QuantitativePaper.vectorMeasureHessianMatrix_trace_square⟩

theorem posteriorNative : PosteriorNativeStatement :=
  ⟨@HexagonPaper.posterior_self_overlap_both_models,
    @HexagonPaper.posterior_self_overlap_zero⟩

theorem windowDensityNative : WindowDensityNativeStatement :=
  ⟨@QuantitativeFollowup.vectorCenteredKernelScore_future_comparison,
    @QuantitativeFollowup.vectorCenteredKernelScore_past_comparison⟩

theorem selectedNative : SelectedNativeStatement :=
  ⟨@FRSB.isParisiMinimizer_selected,
    @FRSB.parisiMeasure_no_atom_zero_of_support_interval,
    @FRSB.selected_minimizer_full_support,
    @FRSB.parisiMinimizer_unique⟩

theorem refUpperNative : RefUpperNativeStatement :=
  @QuantitativeFollowup.scalar_density_bound_uniform_minimizers

theorem refLowerNative : RefLowerNativeStatement :=
  @QuantitativeFollowup.scalar_root_density_measure_lower

theorem refMultNative : RefMultNativeStatement :=
  @QuantitativeFollowup.scalar_reference_multiplier

theorem scalarPDENative.{u, v} : ScalarPDENativeStatement.{u, v} :=
  ⟨@FRSB.parisiPotential_even,
    @FRSB.tendsto_spatialDerivativeBCF_of_weak,
    @FRSB.tendstoUniformlyOn_parisiPotential_of_weak,
    @Paper.parisiSpatialDerivatives_continuous_bounded,
    @Paper.parisiPotential_terminal,
    @Paper.parisiPDE_wellPosed,
    @FRSB.parisiSpatialJet_eq_iteratedDeriv,
    @FRSB.continuous_parisiSpatialJet_succ⟩

theorem scalarStateNative : ScalarStateNativeStatement :=
  ⟨@FRSB.optimalState_integral_equation,
    @HexagonPaper.scalar_variance_magnetization_observed_condExp,
    @HexagonPaper.scalar_variance_magnetization_initial,
    @HexagonPaper.scalar_variance_brownian_coefficient,
    @HexagonPaper.scalar_variance_magnetization_stochastic_identity,
    @FRSB.stoppedCurvature_eq_physical,
    @FRSB.tendsto_optimalMLeftSum_L2⟩

theorem scalarJetsNative : ScalarJetsNativeStatement :=
  ⟨@QuantitativeFollowup.supporting_printed_scalar_spatial_bounds,
    @HexagonPaper.currentScalarPositiveSpatialJetBound⟩

theorem scalarRightNative : ScalarRightNativeStatement :=
  ⟨@HexagonPaper.scalarVarianceK_eq_GammaPrime,
    @HexagonPaper.scalar_variance_Gamma_hasDerivWithinAt,
    @FRSB.GammaPrime_interval_integral⟩

theorem scalarContNative : ScalarContNativeStatement :=
  @QuantitativeFollowup.scalar_multiplier_continuity

theorem scalarKrootNative : ScalarKrootNativeStatement :=
  @QuantitativeFollowup.scalarGamma_window_bound

theorem responseNative : ResponseNativeStatement :=
  ⟨@HexagonPaper.scalar_response_identity,
    @QuantitativeFollowup.scalarLevelTransport_eq_affine,
    @QuantitativeFollowup.scalarResponseL2Operator_test_coeFn,
    @QuantitativeFollowup.strictMono_scalarLevelTransport⟩

theorem responseDomNative : ResponseDomNativeStatement :=
  @QuantitativeFollowup.scalar_multiplier_domination

theorem cavityLawNative : CavityLawNativeStatement :=
  ⟨@QuantitativeFollowup.followupCavityD_identity,
    @QuantitativeFollowup.followupCavityD_window,
    @QuantitativeFollowup.anisotropicMeasureState_equation,
    @QuantitativeFollowup.followupCavityRowCoupling_square⟩

theorem treeNative : TreeNativeStatement :=
  ⟨@HexagonPaper.tree_likelihood_arbitrary_profile,
    @QuantitativeFollowup.anisotropicRecordedEnergyProbability_measure,
    @QuantitativeFollowup.tendsto_anisotropicRecordedEnergyProbability_grid,
    @QuantitativeFollowup.anisotropicRecordedEnergyProbability_grid_finite_realization,
    @QuantitativeFollowup.anisotropicBinarySpinProbability_eq_fresh_pair,
    @QuantitativeFollowup.tendsto_anisotropicDyadicTailPotential⟩

theorem streamNative : StreamNativeStatement :=
  @HexagonPaper.cavity_streaming_arbitrary_profile

theorem positiveNative : PositiveNativeStatement :=
  @QuantitativeFollowup.cavityNative_positive_spin_comparison

theorem stableTraceNative : StableTraceNativeStatement :=
  ⟨@QuantitativeFollowup.followup_actual_full_variance_trace,
    @QuantitativeFollowup.followupCavityCppFunction_taylor⟩

theorem stableCovNative.{u, v} : StableCovNativeStatement.{u, v} :=
  ⟨@QuantitativeFollowup.followup_cavity_covariance_trace_data,
    @QuantitativeFollowup.cavityResidualPenaltyAt_eq_square,
    @QuantitativeFollowup.cavityRestResponseTrace_hasSum⟩

theorem stableSignNative : StableSignNativeStatement :=
  @QuantitativeFollowup.followup_signed_response_estimate

theorem stableTaylorNative : StableTaylorNativeStatement :=
  ⟨@QuantitativeFollowup.followup_cavity_taylor_remainder,
    @QuantitativeFollowup.cavityCubicPairMoment_eq_fresh,
    @QuantitativeFollowup.cavityPhysicalCubicSupremum_bounds⟩

theorem stableRestNative : StableRestNativeStatement :=
  @QuantitativeFollowup.followup_cavity_four_rest_variance_comparison

theorem quarticNative.{u} : QuarticNativeStatement.{u} := by
  intro W _ P V _ M hM hM4 n
  exact StochasticCalculus.Martingale.sum_integral_fourth_increments_le hM hM4 n
end SKUpper
