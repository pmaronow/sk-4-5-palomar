module

public import SKUpper.Statements.VI.StableTraceParts
import QuantitativeFollowup.SmallIntervalDecomposition
import QuantitativeFollowup.SmallIntervalNormalization

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon QuantitativeFollowup QuantitativePaper

namespace SKUpper

private theorem stableTrace_native_signed_and_taylor_bounds :
    ∀ D : Trial, ∀ h : StableOrdinary D,
      let ht := stableTimeRange D h
      |stableSignedResponse D ht| ≤ (stableRestWeights D ht).1 +
          24 * (stableRestWeights D ht).2 ∧
      |stableTaylorRemainder D ht| ≤
        followupCavityCppTaylorCubicConstant D.β * stableCubic D ht := by
  intro D h
  let ht := stableTimeRange D h
  have hρ : D.ρ ∈ Ioc (0 : ℝ) 1 := stableTimeRange D h
  have hN : 2 ≤ D.N := h.2.1
  have hn : 0 < stableRestSize D := by
    dsimp [stableRestSize]
    omega
  have ha : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hsigned := (followup_signed_response_estimate (n := stableRestSize D) hn
    D.profile.val D.β D.ρ D.s
    D.positiveBeta hρ ha D.profile.property).1
  have hfloor : D.s ≤ Paper.parisiCDF D.profile.val 0 := by
    have hh := (QuantitativePaper.mem_scalarFloor_iff D.s D.profile.val).mp
      D.profile.property
    rw [QuantitativePaper.zeroMass_eq_parisiCDF_zero] at hh
    exact hh
  have htaylor := (followup_cavity_taylor_remainder (n := stableRestSize D)
    hn D.β D.ρ D.positiveBeta
    hρ D.profile.val D.s ha hfloor).2
  constructor
  · simpa [stableSignedResponse, stableRestWeights, stableRestRow,
      stableScalarBeta, freeMeasure, ht, stableRestSize] using hsigned
  · simpa [stableTaylorRemainder, stableCubic,
      followupCavityIntegratedTaylorRemainder, ht, stableRestSize] using htaylor

private theorem stableTrace_native_site_and_rest_bounds :
    ∀ D : Trial, ∀ h : StableOrdinary D,
      let ht := stableTimeRange D h
      stableSiteVariance D ht ∈ Icc (0 : ℝ) (1 / 4) ∧
      stableRestVariance D ht ≤
        followupSourceMeanVarianceIntegral (n := stableRestSize D + 1)
            D.profile.val D.β (1 - D.ρ) D.s
            (by have hρ := stableTimeRange D h; linarith [hρ.1]) +
          720 * D.β ^ 2 * Real.exp (21 * D.β ^ 2) * stableCubic D ht +
          1 / (4 * (stableRestSize D : ℝ) ^ 2) := by
  intro D h
  let ht := stableTimeRange D h
  have hρ : D.ρ ∈ Ioc (0 : ℝ) 1 := stableTimeRange D h
  have hN : 2 ≤ D.N := h.2.1
  have hn : 0 < stableRestSize D := by
    dsimp [stableRestSize]
    omega
  have hsucc : stableRestSize D + 1 = D.N := by
    dsimp [stableRestSize]
    omega
  have hnsucc : D.N - 1 + 1 = D.N := by omega
  have ha : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have ha' : D.s ∈ Ioo (0 : ℝ) 1 := ⟨D.floorRange.1, by linarith [D.floorRange.2]⟩
  have hOrd : Ordinary D := h.2.2.2.2
  have hmin : ∀ ν ∈ scalarFloor D.s,
      vectorMeasureFunctional D.N D.profile.val D.β (1 - D.ρ) D.s ≤
        vectorMeasureFunctional D.N ν D.β (1 - D.ρ) D.s := by
    intro ν hν
    simpa [fieldFunctional] using hOrd ⟨ν, hν⟩
  have hsite := followupCavitySiteVariance_bounds (n := stableRestSize D)
    D.β D.ρ hρ D.profile.val D.s ha
  have hmin' : ∀ ν ∈ scalarFloor D.s,
      vectorMeasureFunctional (stableRestSize D + 1) D.profile.val D.β
        (1 - D.ρ) D.s ≤
        vectorMeasureFunctional (stableRestSize D + 1) ν D.β (1 - D.ρ) D.s := by
    simpa [hsucc] using hmin
  have hrest := followup_cavity_four_rest_variance_comparison
    (n := stableRestSize D) hn D.profile.val D.β D.ρ D.s D.positiveBeta
    hρ ha' D.profile.property hmin'
  constructor
  · simpa [stableSiteVariance, stableRestSize, ht] using hsite
  · simpa [stableRestVariance, stableCubic, stableRestRow, stableRestSize, ht] using hrest

private theorem stableTrace_response_factor_bounds :
    ∀ D : Trial, ∀ _h : StableOrdinary D,
      0 ≤ responseFactor D * (1 + D.ρ / 4) ∧
      responseFactor D * (1 + D.ρ / 4) ≤ 1 - 3 * D.ρ / 4 := by
  intro D h
  have hρ : D.ρ ∈ Ioc (0 : ℝ) 1 := stableTimeRange D h
  let x : ℝ := ((D.N : ℝ) - 1) / (D.N : ℝ)
  have hNpos : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hNone : 1 ≤ (D.N : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr D.positiveSize.ne')
  have hx0 : 0 ≤ x := by
    dsimp [x]
    apply div_nonneg
    · linarith
    · exact hNpos.le
  have hx1 : x ≤ 1 := by
    dsimp [x]
    exact (div_le_one hNpos).2 (by linarith)
  have hα : 0 ≤ incidentVariance D := by
    unfold incidentVariance
    have htime : 0 ≤ oldTime D := by
      dsimp [oldTime]
      linarith [hρ.2]
    have hNminus : 0 ≤ (D.N : ℝ) - 1 := by linarith
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg D.β) htime) hNminus) hNpos.le
  have hd : 0 < scalarSpeed D := by
    unfold scalarSpeed fieldSpeed
    exact (mul_pos (sq_pos_of_ne_zero D.positiveBeta.ne') hρ.1).trans_le
      (le_add_of_nonneg_right hα)
  have hαeq : incidentVariance D = D.β ^ 2 * (1 - D.ρ) * x := by
    unfold incidentVariance
    rw [oldTime]
    dsimp [x]
    field_simp [hNpos.ne']
  have hαbound : incidentVariance D ≤ D.β ^ 2 * (1 - D.ρ) := by
    rw [hαeq]
    calc
      D.β ^ 2 * (1 - D.ρ) * x ≤ D.β ^ 2 * (1 - D.ρ) * 1 :=
        mul_le_mul_of_nonneg_left hx1
          (mul_nonneg (sq_nonneg D.β) (sub_nonneg.mpr hρ.2))
      _ = D.β ^ 2 * (1 - D.ρ) := by ring
  have hαratio : incidentVariance D / scalarSpeed D ≤ 1 - D.ρ := by
    apply (div_le_iff₀ hd).2
    have hmul := mul_le_mul_of_nonneg_right hαbound hρ.1.le
    unfold scalarSpeed fieldSpeed
    nlinarith [hmul]
  have hratio0 : 0 ≤ incidentVariance D / scalarSpeed D :=
    div_nonneg hα hd.le
  have hfac : responseFactor D = x * (incidentVariance D / scalarSpeed D) := by
    unfold responseFactor x
    ring
  have hfac0 : 0 ≤ responseFactor D := by
    rw [hfac]
    exact mul_nonneg hx0 hratio0
  have hfac1 : responseFactor D ≤ 1 - D.ρ := by
    rw [hfac]
    calc
      x * (incidentVariance D / scalarSpeed D) ≤ x * (1 - D.ρ) :=
        mul_le_mul_of_nonneg_left hαratio hx0
      _ ≤ 1 * (1 - D.ρ) :=
        mul_le_mul_of_nonneg_right hx1 (by linarith [hρ.2])
      _ = 1 - D.ρ := by ring
  have hq : 0 ≤ 1 + D.ρ / 4 := by linarith [hρ.1]
  refine ⟨mul_nonneg hfac0 hq, ?_⟩
  calc
    responseFactor D * (1 + D.ρ / 4) ≤ (1 - D.ρ) * (1 + D.ρ / 4) :=
      mul_le_mul_of_nonneg_right hfac1 hq
    _ ≤ 1 - 3 * D.ρ / 4 := by nlinarith [sq_nonneg D.ρ]

private theorem stableTrace_native_variance_formula :
    ∀ D : Trial, ∀ h : StableOrdinary D,
      let ht := stableTimeRange D h
      stableSiteVariance D ht ∈ Icc (0 : ℝ) (1 / 4) ∧
      vectorIntegratedSelfOverlapVariance (n := D.N) D.profile.val D.s D.β
          (1 - D.ρ) (by have hρ := stableTimeRange D h; linarith [hρ.1]) =
        stableSiteVariance D ht / (D.N : ℝ) +
          ((stableRestSize D : ℝ) / (D.N : ℝ)) *
            (incidentVariance D / stableScalarSpeed D * stableResponseTrace D ht -
              incidentVariance D / 2 *
                followupCavityPenalty (stableRestSize D) D.β D.ρ D.positiveBeta
                  (stableTimeRange D h) D.profile.val D.s +
              incidentVariance D * stableSignedResponse D ht +
              stableTaylorRemainder D ht) := by
  intro D h
  let ht := stableTimeRange D h
  have hρ : D.ρ ∈ Ioc (0 : ℝ) 1 := stableTimeRange D h
  have hN : 2 ≤ D.N := h.2.1
  have hn : 0 < stableRestSize D := by
    dsimp [stableRestSize]
    omega
  have hnsucc : stableRestSize D + 1 = D.N := by
    dsimp [stableRestSize]
    omega
  have hcastSub : ((D.N - 1 : ℕ) : ℝ) = (D.N : ℝ) - 1 := by
    simpa only [Nat.cast_one] using
      (Nat.cast_sub (show 1 ≤ D.N by omega) :
        ((D.N - 1 : ℕ) : ℝ) = (D.N : ℝ) - (1 : ℕ))
  have hAlpha : incidentVariance D =
      followupCavityAlpha (stableRestSize D) D.β D.ρ := by
    unfold incidentVariance oldTime stableRestSize followupCavityAlpha
    rw [hcastSub]
    ring
  have ha : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have ha' : D.s ∈ Ioo (0 : ℝ) 1 := ⟨D.floorRange.1, by linarith [D.floorRange.2]⟩
  have hOrd : Ordinary D := h.2.2.2.2
  have hmin0 : ∀ ν ∈ scalarFloor D.s,
      vectorMeasureFunctional D.N D.profile.val D.β (1 - D.ρ) D.s ≤
        vectorMeasureFunctional D.N ν D.β (1 - D.ρ) D.s := by
    intro ν hν
    simpa [fieldFunctional] using hOrd ⟨ν, hν⟩
  have hmin : ∀ ν ∈ scalarFloor D.s,
      vectorMeasureFunctional (stableRestSize D + 1) D.profile.val D.β
        (1 - D.ρ) D.s ≤
        vectorMeasureFunctional (stableRestSize D + 1) ν D.β (1 - D.ρ) D.s := by
    simpa [hnsucc] using hmin0
  have hfloor : D.s ≤ Paper.parisiCDF D.profile.val 0 := by
    have hh := (QuantitativePaper.mem_scalarFloor_iff D.s D.profile.val).mp
      D.profile.property
    rw [QuantitativePaper.zeroMass_eq_parisiCDF_zero] at hh
    exact hh
  have hNpos : 0 < D.N := D.positiveSize
  have hone := followupCavity_minimizer_no_upper_atom (n := D.N) hNpos D.profile.val D.β
    (1 - D.ρ) D.s D.positiveBeta.ne' (by have hh := hρ.1; linarith)
    ha' D.profile.property hmin0
  have hformula := followup_actual_full_variance_trace (n := stableRestSize D)
    hn D.β D.ρ D.positiveBeta hρ D.profile.val D.s ha D.profile.property hone
  constructor
  · simpa [stableSiteVariance, stableRestSize, ht] using hformula.1
  · simpa [stableSiteVariance, stableResponseTrace, stableSignedResponse,
      stableTaylorRemainder, followupCavityIntegratedTaylorRemainder,
      stableRestRow, stableScalarBeta, stableScalarSpeed, freeMeasure,
      stableRestSize, ht, hnsucc, hAlpha]
      using hformula.2

private theorem stableTrace_future_penalty_eq_native :
    ∀ D : Trial, ∀ h : StableOrdinary D,
      let ht := stableTimeRange D h
      stableFuturePenalty D ht =
        followupCavityPenalty (stableRestSize D) D.β D.ρ D.positiveBeta ht
          D.profile.val D.s := by
  intro D h
  let ht := stableTimeRange D h
  have hρ : D.ρ ∈ Ioc (0 : ℝ) 1 := stableTimeRange D h
  let R := stableRestRow D ht
  let β0 := stableScalarBeta D
  have hβ0 : β0 ≠ 0 := stableScalarBeta_ne D hρ
  have htail (r z : Level) (ω : Paper.BrownianSample × stableRestSample D)
      (hrz : r < z) :
      cavityScalarFutureCenteredTail β0 D.profile.val r (ω.1, z) *
          cavityRestFutureResidualTail R D.profile.val r (ω.2, z) =
        stableFutureIntegrand D ht r z ω := by
    simp only [cavityScalarFutureCenteredTail, ite_eq_left hrz]
    rw [cavityScalarFutureMean_eq_gamma β0 hβ0 D.profile.val r z hrz.le]
    simp [cavityRestFutureResidualTail,
      stableFutureIntegrand, stableScalarStrictSquare, stableRestSquare,
      stableRestStrictSquare, stableGamma, stableRestRow, stableScalarBeta,
      hrz]
    rfl
  have hout (r : Level) (z : Level) (ω : Paper.BrownianSample × stableRestSample D)
      (hz : z ∉ Set.Ioi r) :
      cavityScalarFutureCenteredTail β0 D.profile.val r (ω.1, z) *
          cavityRestFutureResidualTail R D.profile.val r (ω.2, z) = 0 := by
    have hrz : ¬ r < z := by simpa using hz
    simp [cavityScalarFutureCenteredTail, cavityRestFutureResidualTail, hrz]
  have hinner (r : Level) (ω : Paper.BrownianSample × stableRestSample D) :
      (∫ z in Set.Ioi r, stableFutureIntegrand D ht r z ω ∂freeMeasure D) =
        ∫ z, cavityScalarFutureCenteredTail β0 D.profile.val r (ω.1, z) *
          cavityRestFutureResidualTail R D.profile.val r (ω.2, z) ∂freeMeasure D := by
    calc
      _ = ∫ z in Set.Ioi r, cavityScalarFutureCenteredTail β0 D.profile.val r
            (ω.1, z) * cavityRestFutureResidualTail R D.profile.val r (ω.2, z)
              ∂freeMeasure D := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro z hz
          exact (htail r z ω hz).symm
      _ = ∫ z, cavityScalarFutureCenteredTail β0 D.profile.val r (ω.1, z) *
            cavityRestFutureResidualTail R D.profile.val r (ω.2, z) ∂freeMeasure D :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hout r z ω hz)
  unfold stableFuturePenalty futureSquare followupCavityPenalty cavityResidualPenalty
  apply integral_congr_ae
  filter_upwards with r
  rw [cavityResidualPenaltyAt_eq_square]
  apply integral_congr_ae
  filter_upwards with ω
  rw [hinner r ω]
  rfl

theorem stableTraceFloorRangeV2 (D : Trial) : D.s ∈ Ioo (0 : ℝ) 1 :=
  ⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩

theorem stableTraceOldTimeV2 (D : Trial) (h : StableOrdinary D) : oldTime D < 1 := by
  unfold oldTime
  linarith [(stableTimeRange D h).1]

theorem stableTraceOrdinaryMinimizerV2 (D : Trial) (h : Ordinary D) :
    ∀ ν ∈ scalarFloor D.s, vectorMeasureFunctional D.N D.profile.val D.β (oldTime D) D.s ≤
      vectorMeasureFunctional D.N ν D.β (oldTime D) D.s :=
  fun ν hν => h ⟨ν, hν⟩

private theorem traceBudget_variance (D : Trial) :
    integratedVariance D (freeMeasure D) =
      vectorIntegratedSelfOverlapVariance (n := D.N) D.profile.val D.s D.β
        (oldTime D) (oldTimeBound D) := by
  let : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  rw [vectorIntegratedSelfOverlapVariance_eq_free_integral D.positiveSize]
  unfold integratedVariance
  apply integral_congr_ae
  filter_upwards with q
  have hmean : (∫ z, selfOverlap D q z ∂physicalLaw D) = expectedSelfOverlap D q := by
    have hmeas : Measurable (fun z : VectorDisorderBrownianSample D.N =>
        ‖spinMean D q z‖ ^ 2) :=
      ((adapted_vectorMeasureSpinMean D.profile.val D.β (oldTime D) (oldTimeBound D) q).mono
        ((vectorBrownianFiltration D.N).le _) le_rfl).norm.pow_const 2
    unfold selfOverlap vectorSelfOverlap physicalLaw spinMean at *
    rw [integral_div, integral_vectorMeasureSpinPathLaw_sample _ _ _ _ _ _ hmeas,
      integral_vectorMeasureSpinMean_norm_sq_eq_overlap D.positiveSize]
    have hN : (D.N : ℝ) ≠ 0 := (Nat.cast_pos.mpr D.positiveSize).ne'
    change (D.N : ℝ) * expectedSelfOverlap D q / (D.N : ℝ) = _
    exact mul_div_cancel_left₀ _ hN
  change (∫ z, (selfOverlap D q z - expectedSelfOverlap D q) ^ 2 ∂physicalLaw D) =
    variance (selfOverlap D q) (physicalLaw D)
  have hmeas : AEMeasurable (selfOverlap D q) (physicalLaw D) :=
    (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).aemeasurable
  rw [variance_eq_integral hmeas, hmean]

theorem stableTraceLongitudinalV2 (D : Trial) (h : StableOrdinary D) (q : Level) :
    longitudinal D q = vectorMeanDirectionCovariance (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q := by
  let : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have ht := stableTraceOldTimeV2 D h
  have hm := vectorSpinPast_le D.N (q : ℝ).toNNReal
  have hmean := condExp_vectorMeasureOverlapScore (n := D.N) D.profile.val D.β
    (oldTime D) D.s D.positiveBeta.ne' ht q
  have hvar := condVar_vectorMeasureOverlapScore (n := D.N) D.profile.val D.β
    (oldTime D) D.s D.positiveBeta.ne' ht q
  calc
    _ = ∫ z, (spinScore D q z - ((physicalLaw D)[spinScore D q | brownianPast D q]) z) ^ 2
        ∂physicalLaw D := by
      apply integral_congr_ae
      filter_upwards [hmean] with z hz
      change (spinScore D q z - selfOverlap D q z / 2) ^ 2 = _
      change ((physicalLaw D)[spinScore D q | brownianPast D q]) z = _ at hz
      rw [hz]
      rfl
    _ = ∫ z, condVar (brownianPast D q) (spinScore D q) (physicalLaw D) z
        ∂physicalLaw D := (integral_condExp (μ := physicalLaw D) hm).symm
    _ = _ := by
      unfold vectorMeanDirectionCovariance vectorDirectionCovariance brownianPast spinScore physicalLaw
      have hmeas := measurable_vectorMeasureCovarianceQuadratic_random (n := D.N)
        D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q _
        (measurable_vectorMeanOverlap_component D.profile.val D.β (oldTime D) (oldTimeBound D) q)
      rw [integral_congr_ae hvar, integral_div,
        integral_vectorMeasureSpinPathLaw_sample _ _ _ _ _ _ hmeas]

theorem stableTraceDefectDecompositionV2 (D : Trial) (h : StableOrdinary D) :
    defect D = integratedVariance D (freeMeasure D) + stablePhysicalThermal D := by
  have hd := smallInterval_defect_decomposition D.positiveSize D.profile.val D.s D.β
    (oldTime D) D.positiveBeta.ne' (stableTraceOldTimeV2 D h) (stableTraceFloorRangeV2 D)
    D.profile.property (stableTraceOrdinaryMinimizerV2 D h.2.2.2.2)
  rw [traceBudget_variance D, stablePhysicalThermal, defect, hd]
  simp only [thermalTrace, stableTraceLongitudinalV2 D h, freeMeasure,
    vectorMeanDirectionCovarianceIntegral]
  ac_rfl

theorem stableTraceScalarSpeedV2 (D : Trial) (hN : 2 ≤ D.N) :
    stableScalarSpeed D = scalarSpeed D := by
  have hsub : 1 ≤ D.N := by omega
  simp only [stableRestSize, followupCavityD, scalarSpeed, fieldSpeed, followupCavityC,
    incidentVariance, followupCavityAlpha, oldTime, Nat.cast_sub hsub, Nat.cast_one]
  ring_nf

theorem stableTraceExactBudgetV2 :
    ∀ D : Trial, ∀ h : StableOrdinary D,
      let ht := stableTimeRange D h
      let V := integratedVariance D (freeMeasure D)
      let G := stableCubic D ht
      let W := stableRestWeights D ht
      let α := incidentVariance D
      let d := stableScalarSpeed D
      let n := stableRestSize D
      stableSiteVariance D ht ∈ Icc (0 : ℝ) (1/4) ∧
      V = stableSiteVariance D ht / (D.N : ℝ) + (n : ℝ) / (D.N : ℝ) *
        (α / d * stableResponseTrace D ht - α / 2 * stableFuturePenalty D ht +
          α * stableSignedResponse D ht + stableTaylorRemainder D ht) ∧
      |stableSignedResponse D ht| ≤ W.1 + 24 * W.2 ∧
      |stableTaylorRemainder D ht| ≤ followupCavityCppTaylorCubicConstant D.β * G ∧
      stableRestVariance D ht ≤ V + 720 * D.β^2 * Real.exp (21 * D.β^2) * G + 1 / (4 * (n : ℝ)^2) ∧
      0 ≤ responseFactor D * (1 + D.ρ / 4) ∧
      responseFactor D * (1 + D.ρ / 4) ≤ 1 - 3 * D.ρ / 4 ∧
      defect D = V + stablePhysicalThermal D := by
  intro D h
  dsimp only
  obtain ⟨hsite, hidentity⟩ := stableTrace_native_variance_formula D h
  obtain ⟨hsigned, htaylor⟩ := stableTrace_native_signed_and_taylor_bounds D h
  obtain ⟨hfactor0, hfactor⟩ := stableTrace_response_factor_bounds D h
  have hN : 2 ≤ D.N := h.2.1
  have hfull : D.N - 1 + 1 = D.N := by omega
  refine ⟨hsite, ?_, hsigned, htaylor, ?_, hfactor0, hfactor, stableTraceDefectDecompositionV2 D h⟩
  · rw [traceBudget_variance, stableTrace_future_penalty_eq_native D h]
    exact hidentity
  · rw [traceBudget_variance, vectorIntegratedSelfOverlapVariance_eq_free_integral D.positiveSize]
    have hrest := (stableTrace_native_site_and_rest_bounds D h).2
    have hsize := congrArg (fun m : ℕ => followupSourceMeanVarianceIntegral (n := m)
      D.profile.val D.β (1 - D.ρ) D.s (by linarith [(stableTimeRange D h).1])) hfull
    rw [hsize] at hrest
    simpa only [followupSourceMeanVarianceIntegral, oldTime] using hrest

end SKUpper
