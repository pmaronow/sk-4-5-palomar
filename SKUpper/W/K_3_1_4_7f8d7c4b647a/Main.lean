module
public import SKUpper.Statements.I.QuantileTangentParts

open MeasureTheory Set

private theorem weighted_cdf_eq_free_rank_moment (D : SKUpper.Trial) :
    (∫ x in (0 : ℝ)..1, x * SKUpper.cdf D x) =
      (1 - ∫ w, (SKUpper.canonicalFreeRank D w)^2 ∂SKUpper.freeRanks D.s) / 2 := by
  classical
  let μ : Paper.ParisiMeasure := D.profile.val
  let s : ℝ := D.s
  have hs : s ∈ Icc (0 : ℝ) 1 := by
    rcases D.floorRange with ⟨hs0, hs1⟩
    exact ⟨le_of_lt hs0, le_trans hs1 (by norm_num)⟩
  have hμ : μ ∈ QuantitativePaper.scalarFloor s := D.profile.property
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  letI : IsFiniteMeasure ν := by
    dsimp [ν]
    exact isFiniteMeasure_restrict.mpr (by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top)
  letI : IsFiniteMeasure (μ : Measure Paper.Overlap) := inferInstance
  let g : Paper.Overlap → ℝ := fun q => (q : ℝ)^2
  have hgmeas : Measurable g := (continuous_subtype_val.pow 2).measurable
  have hgint : Integrable g (μ : Measure Paper.Overlap) := by
    apply Integrable.of_bound hgmeas.aestronglyMeasurable 1
    filter_upwards with q
    dsimp [g]
    rw [abs_of_nonneg (sq_nonneg (q : ℝ))]
    nlinarith [q.property.1, q.property.2]
  have hinner (q : Paper.Overlap) :
      (∫ x in (0 : ℝ)..1, x * (if (q : ℝ) ≤ x then (1 : ℝ) else 0)) =
        (1 - (q : ℝ)^2) / 2 := by
    let f : ℝ → ℝ := fun x => x * (if (q : ℝ) ≤ x then 1 else 0)
    have hlow : EqOn f (fun _ => (0 : ℝ)) (uIoo 0 (q : ℝ)) := by
      intro x hx
      simp only [uIoo_of_le q.property.1] at hx
      simp [f, not_le_of_gt hx.2]
    have hupp : EqOn f (fun x => x) (uIoo (q : ℝ) 1) := by
      intro x hx
      simp only [uIoo_of_le q.property.2] at hx
      simp [f, hx.1.le]
    have h0i : IntervalIntegrable f volume 0 (q : ℝ) :=
      (intervalIntegrable_congr_uIoo hlow).mpr intervalIntegrable_const
    have hid : IntervalIntegrable (fun x : ℝ => x) volume (q : ℝ) 1 := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le q.property.2).2
      exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc
    have h1i : IntervalIntegrable f volume (q : ℝ) 1 :=
      (intervalIntegrable_congr_uIoo hupp).mpr hid
    have h0 : (∫ x in (0 : ℝ)..(q : ℝ), f x) = 0 := by
      rw [intervalIntegral.integral_congr_uIoo hlow]
      simp
    have h1 : (∫ x in (q : ℝ)..1, f x) = (1 - (q : ℝ)^2) / 2 := by
      rw [intervalIntegral.integral_congr_uIoo hupp, integral_id]
      ring
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0i h1i
    change (∫ x in (0 : ℝ)..1, f x) = (1 - (q : ℝ)^2) / 2
    rw [h0, h1, zero_add] at hadd
    exact hadd.symm
  let f : ℝ × Paper.Overlap → ℝ := fun p =>
    p.1 * (if (p.2 : ℝ) ≤ p.1 then (1 : ℝ) else 0)
  have hfmeas : Measurable f := by
    dsimp [f]
    apply Measurable.mul measurable_fst
    exact measurable_const.ite
      ((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_fst).measurableSet)
      measurable_const
  have hprodX : ∀ᵐ p ∂(ν.prod (μ : Measure Paper.Overlap)), p.1 ∈ Ioc (0 : ℝ) 1 := by
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae
      (measurableSet_Ioc.preimage measurable_fst)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Filter.Eventually.of_forall fun _ => hx
  have hfbnd : ∀ᵐ p ∂(ν.prod (μ : Measure Paper.Overlap)), ‖f p‖ ≤ 1 :=
    hprodX.mono fun p hp => by
      dsimp [f]
      rw [abs_mul]
      by_cases hq : (p.2 : ℝ) ≤ p.1
      · simpa [hq, abs_of_nonneg hp.1.le] using hp.2
      · simp [hq]
  have hfint : Integrable f (ν.prod (μ : Measure Paper.Overlap)) :=
    Integrable.of_bound hfmeas.aestronglyMeasurable 1 hfbnd
  have hswapInt :
      Integrable (Function.uncurry (fun (x : ℝ) (q : Paper.Overlap) =>
        x * (if (q : ℝ) ≤ x then (1 : ℝ) else 0)))
        ((volume.restrict (uIoc (0 : ℝ) 1)).prod (μ : Measure Paper.Overlap)) := by
    have hfun : Function.uncurry (fun (x : ℝ) (q : Paper.Overlap) =>
        x * (if (q : ℝ) ≤ x then (1 : ℝ) else 0)) = f := rfl
    rw [hfun]
    simpa [ν, uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hfint
  have hweighted :
      (∫ x in (0 : ℝ)..1, x * Paper.parisiCDF μ x) =
        (1 - ∫ q, (q : ℝ)^2 ∂(μ : Measure Paper.Overlap)) / 2 := by
    have hrewrite :
        (fun x : ℝ => x * Paper.parisiCDF μ x) =
          fun x => ∫ q : Paper.Overlap,
            x * (if (q : ℝ) ≤ x then (1 : ℝ) else 0) ∂(μ : Measure Paper.Overlap) := by
      funext x
      rw [Paper.parisiCDF_eq_integral_upperIndicator μ x]
      exact (integral_const_mul x (fun q : Paper.Overlap =>
        if (q : ℝ) ≤ x then (1 : ℝ) else 0)).symm
    calc
      _ = ∫ x in (0 : ℝ)..1, ∫ q : Paper.Overlap,
            x * (if (q : ℝ) ≤ x then (1 : ℝ) else 0) ∂(μ : Measure Paper.Overlap) := by
            rw [hrewrite]
      _ = ∫ q : Paper.Overlap, ∫ x in (0 : ℝ)..1,
            x * (if (q : ℝ) ≤ x then (1 : ℝ) else 0) ∂volume ∂(μ : Measure Paper.Overlap) :=
            intervalIntegral_integral_swap hswapInt
      _ = ∫ q : Paper.Overlap, (1 - (q : ℝ)^2) / 2 ∂(μ : Measure Paper.Overlap) := by
            apply integral_congr_ae
            filter_upwards with q
            exact hinner q
      _ = (1 - ∫ q, (q : ℝ)^2 ∂(μ : Measure Paper.Overlap)) / 2 := by
            rw [integral_div, integral_sub (integrable_const 1) hgint]
            simp [g]
  have hroot := QuantitativeFollowup.root_add_parisiFreeMeasure μ s hs hμ
  let k : Paper.Overlap → ℝ := fun q => (q : ℝ)^2
  have hkfree : Integrable k (QuantitativeFollowup.parisiFreeMeasure μ s) := by
    letI : IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure μ s) :=
      QuantitativeFollowup.parisiFreeMeasure_finite μ s
    apply Integrable.of_bound hgmeas.aestronglyMeasurable 1
    filter_upwards with q
    dsimp [k]
    rw [abs_of_nonneg (sq_nonneg (q : ℝ))]
    nlinarith [q.property.1, q.property.2]
  have hkroot : Integrable k (ENNReal.ofReal s • Measure.dirac QuantitativePaper.zeroOverlap) := by
    letI : IsFiniteMeasure (ENNReal.ofReal s • Measure.dirac QuantitativePaper.zeroOverlap) := by
      constructor
      simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,
        mul_one]
      exact ENNReal.ofReal_lt_top
    apply Integrable.of_bound hgmeas.aestronglyMeasurable 1
    filter_upwards with q
    dsimp [k]
    rw [abs_of_nonneg (sq_nonneg (q : ℝ))]
    nlinarith [q.property.1, q.property.2]
  have hsplitMoment :
      (∫ q, k q ∂(μ : Measure Paper.Overlap)) =
        ∫ q, k q ∂QuantitativeFollowup.parisiFreeMeasure μ s := by
    calc
      (∫ q, k q ∂(μ : Measure Paper.Overlap)) =
          ∫ q, k q ∂(ENNReal.ofReal s • Measure.dirac QuantitativePaper.zeroOverlap +
            QuantitativeFollowup.parisiFreeMeasure μ s) := by rw [hroot]
      _ = (∫ q, k q ∂(ENNReal.ofReal s • Measure.dirac QuantitativePaper.zeroOverlap)) +
            ∫ q, k q ∂QuantitativeFollowup.parisiFreeMeasure μ s :=
          integral_add_measure hkroot hkfree
      _ = _ := by simp [k, QuantitativePaper.zeroOverlap]
  have hmap :
      (∫ q, (q : ℝ)^2 ∂QuantitativeFollowup.parisiFreeMeasure μ s) =
        ∫ w, (SKUpper.canonicalFreeRank D w)^2 ∂SKUpper.freeRanks D.s := by
    rw [← QuantitativeFollowup.parisiFreeQuantile_printed_open_map μ s]
    change (∫ q, (q : ℝ)^2 ∂
      (Measure.map (QuantitativeFollowup.parisiFreeQuantile μ s)
        (volume.restrict (Ioo (0 : ℝ) (1-s))))) = _
    exact integral_map (QuantitativeFollowup.parisiFreeQuantile_measurable μ s).aemeasurable
      hgmeas.aestronglyMeasurable
  have hMom :
      (∫ q, (q : ℝ)^2 ∂(μ : Measure Paper.Overlap)) =
        ∫ w, (SKUpper.canonicalFreeRank D w)^2 ∂SKUpper.freeRanks D.s := by
    calc
      (∫ q, (q : ℝ)^2 ∂(μ : Measure Paper.Overlap)) = ∫ q, k q ∂(μ : Measure Paper.Overlap) := rfl
      _ = ∫ q, k q ∂QuantitativeFollowup.parisiFreeMeasure μ s := hsplitMoment
      _ = ∫ w, (SKUpper.canonicalFreeRank D w)^2 ∂SKUpper.freeRanks D.s := by
        simpa [k] using hmap
  rw [hMom] at hweighted
  simpa [μ, s, SKUpper.cdf] using hweighted

public theorem SKUpper.W.K_3_1_4_7f8d7c4b647a.main :
    SKUpper.QuantileTangentCompensatorReceiptStatement := by
  constructor
  · exact weighted_cdf_eq_free_rank_moment
  · intro D μ
    let O : SKUpper.Trial := SKUpper.atProfile D μ
    let q : ℝ → ℝ := SKUpper.canonicalFreeRank D
    let q' : ℝ → ℝ := SKUpper.canonicalFreeRank O
    let v : ℝ → ℝ := SKUpper.freeRankVelocity D μ
    let m : ℝ → ℝ := fun w => SKUpper.expectedSelfOverlap D (SKUpper.freeQuantile D w)
    let ν : Measure ℝ := SKUpper.freeRanks D.s
    letI : IsFiniteMeasure ν := by
      dsimp [ν, SKUpper.freeRanks]
      exact isFiniteMeasure_restrict.mpr (by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_ne_top)
    have hqmeas : Measurable q := by
      dsimp only [q]
      exact continuous_subtype_val.measurable.comp
        (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    have hq'meas : Measurable q' := by
      dsimp only [q', O]
      exact continuous_subtype_val.measurable.comp
        (QuantitativeFollowup.parisiFreeQuantile_measurable μ D.s)
    have hmmeas : Measurable m := by
      dsimp only [m]
      simpa only [SKUpper.expectedSelfOverlap, SKUpper.freeQuantile, Function.comp_def] using
        ((QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β
        (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D)).measurable.comp
          (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
        )
    have hvmeas : Measurable v := by
      dsimp [v, SKUpper.freeRankVelocity, q, q']
      exact hq'meas.sub hqmeas
    have hqbound (w : ℝ) : ‖q w‖ ≤ 1 := by
      dsimp [q, SKUpper.canonicalFreeRank, SKUpper.freeQuantile]
      have h := (QuantitativeFollowup.parisiFreeQuantile D.profile.val D.s w).property
      change (QuantitativeFollowup.parisiFreeQuantile D.profile.val D.s w : ℝ) ∈ Icc 0 1 at h
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
    have hq'bound (w : ℝ) : ‖q' w‖ ≤ 1 := by
      dsimp [q', SKUpper.canonicalFreeRank, SKUpper.freeQuantile, O, SKUpper.atProfile]
      have h := (QuantitativeFollowup.parisiFreeQuantile μ D.s w).property
      change (QuantitativeFollowup.parisiFreeQuantile μ D.s w : ℝ) ∈ Icc 0 1 at h
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
    have hmbound (w : ℝ) : ‖m w‖ ≤ 1 := by
      dsimp [m, SKUpper.expectedSelfOverlap, SKUpper.freeQuantile]
      have h := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one
        (n := D.N) D.profile.val D.β (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D)
        (QuantitativeFollowup.parisiFreeQuantile D.profile.val D.s w)
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
    have hvbound (w : ℝ) : ‖v w‖ ≤ 2 := by
      dsimp [v, SKUpper.freeRankVelocity, q, q']
      calc
        ‖SKUpper.canonicalFreeRank O w - SKUpper.canonicalFreeRank D w‖ ≤
            ‖SKUpper.canonicalFreeRank O w‖ + ‖SKUpper.canonicalFreeRank D w‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hq'bound w) (hqbound w)
        _ = 2 := by norm_num
    have hqInt : Integrable q ν := Integrable.of_bound hqmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hqbound)
    have hq'Int : Integrable q' ν := Integrable.of_bound hq'meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hq'bound)
    have hvInt : Integrable v ν := Integrable.of_bound hvmeas.aestronglyMeasurable 2
      (Filter.Eventually.of_forall hvbound)
    have hq2meas : Measurable (fun w => q w ^ 2) := hqmeas.pow_const 2
    have hq2Int : Integrable (fun w => q w ^ 2) ν := by
      apply Integrable.of_bound hq2meas.aestronglyMeasurable 1
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hq := abs_le.mp (by simpa [Real.norm_eq_abs] using hqbound w)
      nlinarith
    have hq'2meas : Measurable (fun w => q' w ^ 2) := hq'meas.pow_const 2
    have hq'2Int : Integrable (fun w => q' w ^ 2) ν := by
      apply Integrable.of_bound hq'2meas.aestronglyMeasurable 1
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hq := abs_le.mp (by simpa [Real.norm_eq_abs] using hq'bound w)
      nlinarith
    have hqvMeas : Measurable (fun w => q w * v w) := hqmeas.mul hvmeas
    have hqvInt : Integrable (fun w => q w * v w) ν := by
      apply Integrable.of_bound hqvMeas.aestronglyMeasurable 2
      filter_upwards with w
      calc
        ‖q w * v w‖ = ‖q w‖ * ‖v w‖ := norm_mul _ _
        _ ≤ 1 * 2 := mul_le_mul (hqbound w) (hvbound w) (norm_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    have hv2Meas : Measurable (fun w => v w ^ 2) := hvmeas.pow_const 2
    have hv2Int : Integrable (fun w => v w ^ 2) ν := by
      apply Integrable.of_bound hv2Meas.aestronglyMeasurable 4
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hv := abs_le.mp (by simpa [Real.norm_eq_abs] using hvbound w)
      nlinarith
    have hmvMeas : Measurable (fun w => m w * v w) := hmmeas.mul hvmeas
    have hmvInt : Integrable (fun w => m w * v w) ν := by
      apply Integrable.of_bound hmvMeas.aestronglyMeasurable 2
      filter_upwards with w
      calc
        ‖m w * v w‖ = ‖m w‖ * ‖v w‖ := norm_mul _ _
        _ ≤ 1 * 2 := mul_le_mul (hmbound w) (hvbound w) (norm_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    have hqmMeas : Measurable (fun w => (q w - m w) * v w) := (hqmeas.sub hmmeas).mul hvmeas
    have hqmInt : Integrable (fun w => (q w - m w) * v w) ν := by
      apply Integrable.of_bound hqmMeas.aestronglyMeasurable 4
      filter_upwards with w
      calc
        ‖(q w - m w) * v w‖ = ‖q w - m w‖ * ‖v w‖ := norm_mul _ _
        _ ≤ (‖q w‖ + ‖m w‖) * 2 := mul_le_mul (norm_sub_le _ _) (hvbound w)
          (norm_nonneg _) (by positivity)
        _ ≤ 4 := by nlinarith [hqbound w, hmbound w]
        _ = 4 := by norm_num
    have hcompD :
        (∫ x in (0 : ℝ)..1, x * SKUpper.cdf D x) =
          (1 - ∫ w, q w ^ 2 ∂ν) / 2 := by
      simpa [q, ν, SKUpper.cdf, SKUpper.canonicalFreeRank, SKUpper.freeRanks] using
        weighted_cdf_eq_free_rank_moment D
    have hcompO :
        (∫ x in (0 : ℝ)..1, x * SKUpper.cdf O x) =
          (1 - ∫ w, q' w ^ 2 ∂ν) / 2 := by
      simpa [q', O, ν, SKUpper.cdf, SKUpper.canonicalFreeRank, SKUpper.freeRanks,
        SKUpper.atProfile] using weighted_cdf_eq_free_rank_moment O
    have hent :
        SKUpper.freeRankEntropy O - SKUpper.freeRankEntropy D =
          SKUpper.trialValue O - SKUpper.trialValue D +
            SKUpper.fieldSpeed D.β D.ρ / 2 *
              ((∫ x in (0 : ℝ)..1, x * SKUpper.cdf O x) -
                ∫ x in (0 : ℝ)..1, x * SKUpper.cdf D x) := by
      simp only [SKUpper.freeRankEntropy]
      have hβ : O.β = D.β := rfl
      have hρ : O.ρ = D.ρ := rfl
      rw [hβ, hρ]
      ring
    have hExpand :
        (∫ w, q' w ^ 2 ∂ν) =
          (∫ w, q w ^ 2 ∂ν) + 2 * (∫ w, q w * v w ∂ν) + ∫ w, v w ^ 2 ∂ν := by
      calc
        (∫ w, q' w ^ 2 ∂ν) =
            ∫ w, (q w ^ 2 + (2 * (q w * v w) + v w ^ 2)) ∂ν := by
              apply integral_congr_ae
              filter_upwards with w
              dsimp [q, q', v, SKUpper.canonicalFreeRank, SKUpper.freeRankVelocity,
                SKUpper.freeQuantile, O, SKUpper.atProfile]
              ring
        _ = (∫ w, q w ^ 2 ∂ν) +
              (2 * (∫ w, q w * v w ∂ν) + ∫ w, v w ^ 2 ∂ν) := by
              calc
                _ = (∫ w, q w ^ 2 ∂ν) + ∫ w, (2 * (q w * v w) + v w ^ 2) ∂ν := by
                  exact integral_add hq2Int ((hqvInt.const_mul 2).add hv2Int)
                _ = _ := by
                  rw [integral_add (hqvInt.const_mul 2) hv2Int, integral_const_mul]
        _ = _ := by ring
    have hSq :
        (∫ w, q' w ^ 2 ∂ν) - ∫ w, q w ^ 2 ∂ν =
          2 * (∫ w, q w * v w ∂ν) + ∫ w, v w ^ 2 ∂ν := by
      linarith [hExpand]
    have hsplit :
        (∫ w, q w * v w ∂ν) =
          (∫ w, (q w - m w) * v w ∂ν) + ∫ w, m w * v w ∂ν := by
      calc
        _ = ∫ w, ((q w - m w) * v w + m w * v w) ∂ν := by
              apply integral_congr_ae
              filter_upwards with w
              ring
        _ = _ := integral_add hqmInt hmvInt
    have hbase :
        SKUpper.trialValue O - SKUpper.trialValue D =
          SKUpper.freeRankEntropy O - SKUpper.freeRankEntropy D +
            SKUpper.fieldSpeed D.β D.ρ / 4 *
              ((∫ w, q' w ^ 2 ∂ν) - ∫ w, q w ^ 2 ∂ν) := by
      rw [hent, hcompO, hcompD]
      ring
    have hdist : SKUpper.rankDistanceSq D.s (SKUpper.canonicalFreeRank O)
        (SKUpper.canonicalFreeRank D) = ∫ w, v w ^ 2 ∂ν := rfl
    rw [hbase, hSq, hsplit, hdist]
    ring
