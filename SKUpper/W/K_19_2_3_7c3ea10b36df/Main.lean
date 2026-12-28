module
public import SKUpper.Statements.VI.StableTraceParts

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon QuantitativeFollowup
open scoped Topology NNReal BigOperators

namespace SKUpper

private def stableFutureXi (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (r : Level) (ω : Paper.BrownianSample × stableRestSample D) : ℝ :=
  ∫ z in Ioi r, stableFutureIntegrand D ht r z ω ∂freeMeasure D

private def stableFutureTailIntegrand (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (r z : Level) (ω : Paper.BrownianSample × stableRestSample D) : ℝ :=
  QuantitativeFollowup.cavityScalarFutureCenteredTail (stableScalarBeta D) D.profile.val r
      (ω.1, z) *
    QuantitativeFollowup.cavityRestFutureResidualTail (stableRestRow D ht) D.profile.val r
      (ω.2, z)

private def stableFutureTailIntegral (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (r : Level) (ω : Paper.BrownianSample × stableRestSample D) : ℝ :=
  ∫ z, stableFutureTailIntegrand D ht r z ω ∂freeMeasure D

private theorem stableFutureIntegrand_eq_tail (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (r z : Level) (ω : Paper.BrownianSample × stableRestSample D) (hrz : r < z) :
    stableFutureIntegrand D ht r z ω = stableFutureTailIntegrand D ht r z ω := by
  simp only [stableFutureIntegrand, stableScalarStrictSquare, stableRestStrictSquare,
    stableRestSquare, stableGamma, stableFutureTailIntegrand,
    QuantitativeFollowup.cavityScalarFutureCenteredTail,
    QuantitativeFollowup.cavityRestFutureResidualTail, if_pos hrz]
  rw [QuantitativeFollowup.cavityScalarFutureMean_eq_gamma
    (stableScalarBeta D) (stableScalarBeta_ne D ht) D.profile.val r z hrz.le]

private theorem stableFutureXi_eq_tailIntegral (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (r : Level) (ω : Paper.BrownianSample × stableRestSample D) :
    stableFutureXi D ht r ω = stableFutureTailIntegral D ht r ω := by
  unfold stableFutureXi stableFutureTailIntegral
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact .of_forall fun z => by
    by_cases hz : r < z
    · rw [Set.indicator_of_mem (show z ∈ Ioi r from hz)]
      exact stableFutureIntegrand_eq_tail D ht r z ω hz
    · rw [Set.indicator_of_notMem (show z ∉ Ioi r from hz)]
      simp [stableFutureTailIntegrand,
        QuantitativeFollowup.cavityScalarFutureCenteredTail,
        QuantitativeFollowup.cavityRestFutureResidualTail, hz]

private theorem measurable_stableFutureTailIntegral (D : Trial)
    (ht : D.ρ ∈ Ioc (0 : ℝ) 1) (r : Level) :
    Measurable (fun ω : Paper.BrownianSample × stableRestSample D =>
      stableFutureTailIntegral D ht r ω) := by
  have hm1 : Measurable (fun x : Level ×
      (Paper.BrownianSample × stableRestSample D) =>
      QuantitativeFollowup.cavityScalarFutureCenteredTail (stableScalarBeta D) D.profile.val r
        (x.2.1, x.1)) := by
    exact (QuantitativeFollowup.measurable_cavityScalarFutureCenteredTail
      (stableScalarBeta D) D.profile.val).comp
      (measurable_const.prodMk (measurable_snd.fst.prodMk measurable_fst))
  have hm2 : Measurable (fun x : Level ×
      (Paper.BrownianSample × stableRestSample D) =>
      QuantitativeFollowup.cavityRestFutureResidualTail (stableRestRow D ht) D.profile.val r
        (x.2.2, x.1)) := by
    exact (QuantitativeFollowup.measurable_cavityRestFutureResidualTail
      (stableRestRow D ht) D.profile.val).comp
      (measurable_const.prodMk (measurable_snd.snd.prodMk measurable_fst))
  have hm : Measurable (fun x : Level ×
      (Paper.BrownianSample × stableRestSample D) =>
      stableFutureTailIntegrand D ht r x.1 x.2) := by
    exact hm1.mul hm2
  change Measurable (fun ω =>
    ∫ z, stableFutureTailIntegrand D ht r z ω ∂freeMeasure D)
  exact (hm.stronglyMeasurable.integral_prod_left'
    (μ := QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)).measurable

private theorem stableFutureTailIntegral_norm_le_one (D : Trial)
    (ht : D.ρ ∈ Ioc (0 : ℝ) 1) (r : Level)
    (ω : Paper.BrownianSample × stableRestSample D) :
    ‖stableFutureTailIntegral D ht r ω‖ ≤ 1 := by
  let ν := freeMeasure D
  haveI : IsFiniteMeasure ν := by
    dsimp [ν, freeMeasure]
    infer_instance
  have hmass : ν.real univ = 1 - D.s := by
    change (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s).real univ = _
    rw [Measure.real, QuantitativeFollowup.parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (by linarith [D.floorRange.2]))]
  have hprod (z : Level) :
      ‖stableFutureTailIntegrand D ht r z ω‖ ≤ 1 := by
    rw [stableFutureTailIntegrand, norm_mul]
    have hs := QuantitativeFollowup.cavityScalarFutureCenteredTail_norm_le
      (stableScalarBeta D) D.profile.val r (ω.1, z)
    have hr := QuantitativeFollowup.cavityRestFutureResidualTail_norm_le
      (stableRestRow D ht) D.profile.val r (ω.2, z)
    calc
      _ = ‖QuantitativeFollowup.cavityScalarFutureCenteredTail
            (stableScalarBeta D) D.profile.val r (ω.1, z)‖ *
          ‖QuantitativeFollowup.cavityRestFutureResidualTail
            (stableRestRow D ht) D.profile.val r (ω.2, z)‖ := rfl
      _ ≤ 1 * ‖QuantitativeFollowup.cavityRestFutureResidualTail
            (stableRestRow D ht) D.profile.val r (ω.2, z)‖ :=
        mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ ≤ 1 := by
        exact (mul_le_mul_of_nonneg_left hr (by norm_num : 0 ≤ (1 : ℝ))).trans_eq (by ring)
  have hI := norm_integral_le_of_norm_le_const (μ := ν) (C := 1) (.of_forall hprod)
  change ‖∫ z, stableFutureTailIntegrand D ht r z ω ∂ν‖ ≤ 1
  calc
    _ ≤ 1 * ν.real univ := hI
    _ ≤ 1 := by rw [hmass]; nlinarith [D.floorRange.1]

private theorem stableFutureXi_zero (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (ω : Paper.BrownianSample × stableRestSample D) :
    stableFutureXi D ht 0 ω = 0 := by
  rw [stableFutureXi_eq_tailIntegral]
  unfold stableFutureTailIntegral
  refine integral_eq_zero_of_ae ?_
  exact .of_forall fun z => by
    by_cases hz : (0 : Level) < z
    · have hs : QuantitativeFollowup.cavityScalarFutureCenteredTail
        (stableScalarBeta D) D.profile.val 0 (ω.1, z) = 0 := by
        simp only [QuantitativeFollowup.cavityScalarFutureCenteredTail, if_pos hz]
        rw [QuantitativeFollowup.cavityScalarFutureSquare,
          QuantitativeFollowup.scalarPhysicalState_root (stableScalarBeta D)
            (stableScalarBeta_ne D ht) D.profile.val ω.1,
          QuantitativeFollowup.scalarFutureSquare_root (stableScalarBeta D)
            (stableScalarBeta_ne D ht) D.profile.val z,
          QuantitativeFollowup.cavityScalarFutureMean_eq_gamma (stableScalarBeta D)
            (stableScalarBeta_ne D ht) D.profile.val 0 z hz.le]
        ring
      simp [stableFutureTailIntegrand, hs]
    · simp [stableFutureTailIntegrand,
        QuantitativeFollowup.cavityScalarFutureCenteredTail,
        QuantitativeFollowup.cavityRestFutureResidualTail, hz]

private theorem stableFuturePenaltyAt_eq (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (r : Level) :
    QuantitativeFollowup.cavityResidualPenaltyAt (stableScalarBeta D)
      (stableRestRow D ht) D.profile.val D.s r =
      ∫ ω : Paper.BrownianSample × stableRestSample D,
        (stableFutureXi D ht r ω)^2 ∂
          (Paper.canonicalBrownianMeasure.prod (stableRestLaw D ht)) := by
  rw [QuantitativeFollowup.cavityResidualPenaltyAt_eq_square]
  apply integral_congr_ae
  exact .of_forall fun ω => by
    change (stableFutureTailIntegral D ht r ω)^2 = (stableFutureXi D ht r ω)^2
    exact congrArg (fun x : ℝ => x^2)
      (stableFutureXi_eq_tailIntegral D ht r ω).symm

theorem stableTraceStrictFuturePenalty_of_deps :
    StableTraceStrictFuturePenaltyStatement := by
  intro D h
  dsimp only
  let ht := stableTimeRange D h
  let R := stableRestRow D ht
  let P := Paper.canonicalBrownianMeasure.prod (stableRestLaw D ht)
  let ξ := fun (r : Level) ω => stableFutureXi D ht r ω
  have hpenalty (r : Level) :
      QuantitativeFollowup.cavityResidualPenaltyAt (stableScalarBeta D) R
        D.profile.val D.s r = ∫ ω, (ξ r ω)^2 ∂P := by
    exact stableFuturePenaltyAt_eq D ht r
  have htrace : stableTracePenalty D ht = stableFuturePenalty D ht := by
    change (∫ r, QuantitativeFollowup.cavityResidualPenaltyAt (stableScalarBeta D) R
      D.profile.val D.s r ∂freeMeasure D) =
      ∫ r, (∫ ω, (ξ r ω)^2 ∂P) ∂freeMeasure D
    apply integral_congr_ae
    exact .of_forall hpenalty
  have hnonneg : 0 ≤ stableFuturePenalty D ht := by
    unfold stableFuturePenalty futureSquare
    exact integral_nonneg fun r => integral_nonneg fun ω => sq_nonneg (ξ r ω)
  have hvariance : 0 ≤ incidentVariance D := by
    unfold incidentVariance oldTime
    have hρ0 : 0 ≤ D.ρ := D.timeRange.1
    have hρ1 : D.ρ ≤ 1 := D.timeRange.2
    have hN : (1 : ℝ) ≤ (D.N : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt D.positiveSize))
    positivity
  have hlast : -(incidentVariance D / 2) * stableFuturePenalty D ht ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg
    · nlinarith [hvariance]
    · exact hnonneg
  refine ⟨?_, ?_, ?_, ?_, htrace, hnonneg, hlast⟩
  · intro ω
    exact stableFutureXi_zero D ht ω
  · intro r
    have hmeas : Measurable (fun ω : Paper.BrownianSample × stableRestSample D => ξ r ω) := by
      change Measurable (fun ω => stableFutureXi D ht r ω)
      rw [show (fun ω => stableFutureXi D ht r ω) =
        (fun ω => stableFutureTailIntegral D ht r ω) from
          funext fun ω => stableFutureXi_eq_tailIntegral D ht r ω]
      exact measurable_stableFutureTailIntegral D ht r
    haveI : IsFiniteMeasure P := by
      dsimp [P, stableRestLaw]
      infer_instance
    apply (integrable_const (1 : ℝ)).mono'
      (hmeas.pow_const 2).aestronglyMeasurable
    exact .of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ξ r ω))]
      exact (sq_le_one_iff_abs_le_one _).mpr (by
        have hb := stableFutureTailIntegral_norm_le_one D ht r ω
        have hξ : ‖ξ r ω‖ ≤ 1 := by
          change ‖stableFutureXi D ht r ω‖ ≤ 1
          rw [stableFutureXi_eq_tailIntegral]
          exact hb
        simpa only [Real.norm_eq_abs] using hξ)
  · change Integrable (fun r =>
      ∫ ω, (stableFutureXi D ht r ω)^2 ∂P) (freeMeasure D)
    have houterEq : (fun r => ∫ ω, (stableFutureXi D ht r ω)^2 ∂P) =
        fun r => QuantitativeFollowup.cavityResidualPenaltyAt (stableScalarBeta D)
          R D.profile.val D.s r := by
      funext r
      exact (stableFuturePenaltyAt_eq D ht r).symm
    rw [houterEq]
    exact QuantitativeFollowup.integrable_cavityResidualPenaltyAt
      (stableScalarBeta D) R D.profile.val D.s
  · exact hpenalty

end SKUpper
end
