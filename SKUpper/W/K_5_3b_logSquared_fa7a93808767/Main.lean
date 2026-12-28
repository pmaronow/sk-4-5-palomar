module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.II.SupportTrace
public import SKUpper.Statements.II.WeightedPlantedVarianceParts
public import SKUpper.Statements.II.EarlierDirectionCovariance
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Statements.II.BandThermalTraceLogSquared
import QuantitativeFollowup.DirectionalCovarianceDecay
import QuantitativeFollowup.QuantileWindowResidualAverage
import QuantitativeFollowup.QuantileWindowCost
import QuantitativePaper.VectorMeasureKernelScoreVariance

noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open scoped BigOperators ENNReal NNReal

set_option maxHeartbeats 1200000

namespace SKUpper

private theorem oldTime_lt_one (D : Trial) (hρ : 0 < D.ρ) : oldTime D < 1 := by
  unfold oldTime
  linarith

private theorem nativeSpeed (D : Trial) :
    (1 - oldTime D) * D.β ^ 2 = fieldSpeed D.β D.ρ := by
  unfold oldTime fieldSpeed
  ring

private theorem clockMass_pos (D : Trial) (hρ : 0 < D.ρ) :
    0 < clockMass D.N D.β D.ρ :=
  mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)

private theorem floor_le_cdf (D : Trial) (q : Level) : D.s ≤ cdf D q :=
  scalarFloor_cdf_lower D.profile.property q.property.1

private theorem floor_mem (D : Trial) : D.s ∈ Ioc (0 : ℝ) 1 :=
  ⟨D.floorRange.1, D.floorRange.2.trans (by norm_num)⟩

private theorem longitudinal_eq_direction (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    longitudinal D q =
      vectorMeanDirectionCovariance (n := D.N) D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D) q := by
  let μ := D.profile.val
  let t := oldTime D
  let J := vectorMeasureSpinPathLaw (n := D.N) μ D.β t D.s (oldTimeBound D)
  let := vectorMeasureSpinPathLaw_probability (n := D.N) μ D.β t D.s (oldTimeBound D)
  let V := vectorSpinPast D.N (q : ℝ).toNNReal
  let S := vectorMeasureOverlapScore (n := D.N) μ D.β t (oldTimeBound D) q
  have hV := vectorSpinPast_le D.N (q : ℝ).toNNReal
  have hmean := condExp_vectorMeasureOverlapScore (n := D.N) μ D.β t D.s
    D.positiveBeta.ne' (oldTime_lt_one D hρ) q
  have hvar := condVar_vectorMeasureOverlapScore (n := D.N) μ D.β t D.s
    D.positiveBeta.ne' (oldTime_lt_one D hρ) q
  have hm := measurable_vectorMeasureCovarianceQuadratic_random μ D.β t D.s
    (oldTimeBound D) q (spinMean D q)
    (fun i => measurable_vectorMeanOverlap_component μ D.β t (oldTimeBound D) q i)
  calc
    longitudinal D q = ∫ z, ((S - J[S | V]) ^ 2) z ∂J := by
      apply integral_congr_ae
      filter_upwards [hmean] with z hz
      change (S z - selfOverlap D q z / 2) ^ 2 = (S z - (J[S | V]) z) ^ 2
      rw [hz]
      rfl
    _ = ∫ z, condVar V S J z ∂J := (integral_condExp hV).symm
    _ = ∫ z : Sample D, vectorMeasureCovarianceQuadratic μ D.β t D.s (oldTimeBound D)
        q z.1 (spinMean D q z.1) / (D.N : ℝ) ^ 2 ∂J := integral_congr_ae hvar
    _ = _ := by
      rw [integral_div, integral_vectorMeasureSpinPathLaw_sample μ D.β t D.s
        (oldTimeBound D) _ hm]
      rfl

private theorem native_weighted_variance (hweighted : WeightedPlantedVarianceContinuumWeightedEnergyStatement)
    (D : Trial) (hD : MomentTrial D) (f : Level → ℝ) (hf : Measurable f)
    (K : ℝ) (hb : ∀ q, |f q| ≤ K) :
    variance (vectorMeasureWeightedOverlapScore (n := D.N) D.profile.val D.s D.β
      (oldTime D) (oldTimeBound D) f) (physicalLaw D) ≤
      (4 / clockMass D.N D.β D.ρ) * ∫ q, (f q) ^ 2 / cdf D q ∂freeMeasure D := by
  let μ := D.profile.val
  let t := oldTime D
  let J := physicalLaw D
  let : IsProbabilityMeasure J :=
    vectorMeasureSpinPathLaw_probability μ D.β t D.s (oldTimeBound D)
  let : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite μ D.s
  let W := vectorMeasureWeightedOverlapScore (n := D.N) μ D.s D.β t (oldTimeBound D) f
  have hf₂ : MemLp f 2 (freeMeasure D) :=
    MemLp.of_bound hf.aestronglyMeasurable K (.of_forall fun q => by
      simpa only [Real.norm_eq_abs] using hb q)
  have hg : Integrable (fun q => f q * expectedSelfOverlap D q) (freeMeasure D) := by
    have hm : Measurable (expectedSelfOverlap D) :=
      (vectorMeanOverlap_monotone (n := D.N) μ D.β t D.s D.positiveBeta.ne'
        (oldTime_lt_one D hD.2.2.1)).measurable
    apply (integrable_const K).mono' (hf.mul hm).aestronglyMeasurable
    exact .of_forall fun q => by
      have hq := vectorMeanOverlap_nonneg_le_one (n := D.N) μ D.β t D.s (oldTimeBound D) q
      change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at hq
      simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg hq.1]
      exact (mul_le_mul (hb q) hq.2 hq.1 ((abs_nonneg _).trans (hb q))).trans_eq (mul_one _)
  have hW : weightedPlantedScore D f =
      fun z => 2 * W z - ∫ q, f q * expectedSelfOverlap D q ∂freeMeasure D := by
    funext z
    have hi : Integrable (fun q => f q * spinScore D q z) (freeMeasure D) := by
      have hz : Measurable (fun q : Level => (q, z)) :=
        measurable_id.prodMk measurable_const
      have hm : Measurable (fun q => spinScore D q z) := by
        have h := (measurable_uncurry_vectorMeasureOverlapScore (n := D.N) μ D.β t
          (oldTimeBound D)).comp hz
        exact h
      apply (integrable_const (K * (3/2))).mono' (hf.mul hm).aestronglyMeasurable
      exact .of_forall fun q => by
        simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        exact mul_le_mul (hb q) (vectorMeasureOverlapScore_bound μ D.β t (oldTimeBound D) q z)
          (abs_nonneg _) ((abs_nonneg _).trans (hb q))
    have he (q : Level) : f q * (2 * spinScore D q z - expectedSelfOverlap D q) =
        2 * (f q * spinScore D q z) - f q * expectedSelfOverlap D q := by ring
    unfold weightedPlantedScore
    simp_rw [he]
    rw [integral_sub (hi.const_mul 2) hg, integral_const_mul]
    rfl
  have hmW : Measurable W :=
    measurable_vectorMeasureWeightedOverlapScore μ D.s D.β t (oldTimeBound D) f hf
  have hmTwo : Measurable (fun z => 2 * W z) := measurable_const.mul hmW
  have hv : variance (weightedPlantedScore D f) J ≤
      (16 / clockMass D.N D.β D.ρ) * ∫ q, (f q) ^ 2 / cdf D q ∂freeMeasure D :=
    (hweighted D hD f hf hf₂).2.2.2
  rw [hW, variance_sub_const hmTwo.aestronglyMeasurable, variance_const_mul] at hv
  change variance W J ≤ (4 / clockMass D.N D.β D.ρ) * _
  calc
    _ ≤ ((16 / clockMass D.N D.β D.ρ) *
          ∫ q, (f q) ^ 2 / cdf D q ∂freeMeasure D) / 4 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm (variance W J) 4] using hv
    _ = _ := by ring

private theorem mean_increment_moment (D : Trial) (hD : MomentTrial D)
    (hmono : Monotone (expectedSelfOverlap D)) {q : Level} (hq : q ∈ freeSupport D)
    {r u : Level} (hru : r ≤ u) (huq : u ≤ q) :
    (∫ z, ‖spinMean D u z - spinMean D r z‖ ^ 2
      ∂vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) ≤
      4 * (D.N : ℝ) * ((q : ℝ) - r) := by
  have he : (∫ z, ‖spinMean D u z - spinMean D r z‖ ^ 2
      ∂vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) =
      (D.N : ℝ) * (expectedSelfOverlap D u - expectedSelfOverlap D r) :=
    vector_spinMean_increment_second_moment D.positiveSize D.profile.val D.β (oldTime D) D.s
      D.positiveBeta.ne' (oldTime_lt_one D hD.2.2.1) r u hru
  have hrq : (r : ℝ) ≤ q := hru.trans huq
  have hslope := (abs_le.mp (hD.2.2.2 q hq r)).1
  rw [abs_of_nonpos (sub_nonpos.mpr hrq)] at hslope
  rw [he]
  calc
    _ ≤ (D.N : ℝ) * (expectedSelfOverlap D q - expectedSelfOverlap D r) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hmono huq) _) (Nat.cast_nonneg _)
    _ ≤ (D.N : ℝ) * (4 * ((q : ℝ) - r)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem earlier_increment_covariance (D : Trial) (hD : MomentTrial D)
    (hmono : Monotone (expectedSelfOverlap D)) {q : Level} (hq : q ∈ freeSupport D)
    {p r u : Level} (hpu : p ≤ u) (hru : r ≤ u) (huq : u < q)
    (hgap : (q : ℝ) - r ≤ 2 * ((q : ℝ) - u))
    {A : ℝ} (hA : 0 < A) (hAp : A ≤ cdf D p) :
    vectorDirectionCovariance D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
      (fun z => spinMean D u z - spinMean D r z) q ≤
      8 * (D.N : ℝ) / (fieldSpeed D.β D.ρ * A ^ 2) := by
  let μ := D.profile.val
  let t := oldTime D
  let c := fieldSpeed D.β D.ρ
  let b := fun z => spinMean D u z - spinMean D r z
  let I := c * ∫ v in (u : ℝ)..(q : ℝ), (cdf D v) ^ 2
  have ht := oldTime_lt_one D hD.2.2.1
  have hc : 0 < c := mul_pos (sq_pos_of_pos D.positiveBeta) hD.2.2.1
  have hca := mul_pos hc (sq_pos_of_pos hA)
  have hd : 0 < (q : ℝ) - u := sub_pos.mpr huq
  have hIl : c * A ^ 2 * ((q : ℝ) - u) ≤ I := calc
    _ ≤ c * cdf D p ^ 2 * ((q : ℝ) - u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hA.le hAp 2) hc.le) hd.le
    _ ≤ I := by
      simpa only [I, c, cdf, nativeSpeed, μ, t] using
        vectorDirectionDenominator_lower_at μ D.β t ht.le p u q hpu huq.le
  have hIp : 0 < I := (mul_pos hca hd).trans_le hIl
  have hbm : Measurable[vectorBrownianFiltration D.N (u : ℝ).toNNReal] b :=
    (adapted_vectorMeasureSpinMean μ D.β t ht.le u).sub
      ((adapted_vectorMeasureSpinMean μ D.β t ht.le r).mono
        ((vectorBrownianFiltration D.N).mono (Real.toNNReal_mono hru)) le_rfl)
  have hb₂ : MemLp b 2 (vectorMeasureDisorderTilt μ D.β t D.s) :=
    (memLp_vectorMeasureSpinMean μ D.β t D.s ht.le u).sub
      (memLp_vectorMeasureSpinMean μ D.β t D.s ht.le r)
  have hdec : vectorDirectionCovariance μ D.β t D.s ht.le b q ≤
      (∫ z, ‖b z‖ ^ 2 ∂vectorMeasureDisorderTilt μ D.β t D.s) / I := by
    simpa only [vectorDirectionCovariance, I, c, cdf, μ, t, nativeSpeed] using
      (directional_covariance_decay D.positiveSize μ D.β t D.s D.positiveBeta.ne' ht
        D.floorRange.1 D.profile.property u q huq b hbm hb₂).2.2
  have hinc := mean_increment_moment D hD hmono hq hru huq.le
  refine hdec.trans ((div_le_iff₀ hIp).mpr ?_)
  calc
    _ ≤ 4 * (D.N : ℝ) * ((q : ℝ) - r) := hinc
    _ ≤ 8 * (D.N : ℝ) * ((q : ℝ) - u) := by
      have h := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 4 * (D.N : ℝ))
      convert h using 1
      ring
    _ = (8 * (D.N : ℝ) / (c * A ^ 2)) * (c * A ^ 2 * ((q : ℝ) - u)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hca.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hIl (div_nonneg (by positivity) hca.le)

private theorem dyadic_increment_bound (D : Trial) (hD : MomentTrial D)
    (hmono : Monotone (expectedSelfOverlap D)) {p q : Level} (hpq : p ≤ q)
    (hq : q ∈ freeSupport D) {A : ℝ} (hA : 0 < A) (hAp : A ≤ cdf D p) (K : ℕ) :
    vectorMeanCovarianceIncrement (n := D.N) D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) p q ≤
      (K + 1 : ℝ) * (8 * K / (clockMass D.N D.β D.ρ * A ^ 2) +
        4 * ((q : ℝ) - p) * (1 / 2 : ℝ) ^ K) := by
  let μ := D.profile.val
  let t := oldTime D
  let c := fieldSpeed D.β D.ρ
  have ht := oldTime_lt_one D hD.2.2.1
  have hc : 0 < c := mul_pos (sq_pos_of_pos D.positiveBeta) hD.2.2.1
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  by_cases heq : p = q
  · subst p
    simp only [vectorMeanCovarianceIncrement, sub_self, vectorDirectionCovariance,
      vectorMeasureCovarianceQuadratic, PiLp.zero_apply, mul_zero, Finset.sum_const_zero,
      integral_zero, zero_div, zero_mul, add_zero]
    exact mul_nonneg (by positivity) (div_nonneg (by positivity)
      (mul_nonneg (clockMass_pos D hD.2.2.1).le (sq_nonneg _)))
  have hlt := lt_of_le_of_ne hpq heq
  let b := dyadicMeanPiece (n := D.N) μ D.β t ht.le p q hpq K
  have hsum := vectorDirectionCovariance_sum_le μ D.β t D.s D.positiveBeta.ne' ht q b
    (memLp_dyadicMeanPiece μ D.β t D.s ht.le p q hpq K)
  have hb : (fun z => ∑ i : Fin (K + 1), b i z) =
      fun z => spinMean D q z - spinMean D p z :=
    funext (dyadicMeanPiece_sum μ D.β t ht.le p q hpq K)
  rw [hb] at hsum
  have hchain (i : Fin K) :
      vectorDirectionCovariance μ D.β t D.s ht.le (b i.castSucc) q ≤
        8 * (D.N : ℝ) / (c * A ^ 2) := by
    simp only [b, dyadicMeanPiece, Fin.snoc_castSucc]
    have hpu : p ≤ dyadicOverlap p q hpq (i.val + 1) := by
      simpa only [dyadicOverlap_zero] using
        monotone_dyadicOverlap p q hpq (Nat.zero_le (i.val + 1))
    exact earlier_increment_covariance D hD hmono hq hpu
      (monotone_dyadicOverlap p q hpq (Nat.le_succ i.val))
      (dyadicOverlap_lt p q hlt (i.val + 1))
      (dyadicOverlap_gap_double p q hpq i.val).le hA hAp
  have hlast :
      vectorDirectionCovariance μ D.β t D.s ht.le (b (Fin.last K)) q ≤
        4 * (D.N : ℝ) ^ 2 * ((q : ℝ) - p) * (1 / 2 : ℝ) ^ K := by
    have hr := dyadicOverlap_le p q hpq K
    have hdim := vectorDirectionCovariance_le_dimension_moment (n := D.N) μ D.β t D.s
      D.positiveBeta.ne' ht q (b (Fin.last K)) (memLp_dyadicMeanPiece μ D.β t D.s ht.le
        p q hpq K (Fin.last K))
    have hinc := mean_increment_moment D hD hmono hq hr le_rfl
    apply hdim.trans
    have h := mul_le_mul_of_nonneg_left hinc hN.le
    simp only [b, dyadicMeanPiece, Fin.snoc_last]
    refine h.trans_eq ?_
    rw [dyadicOverlap_gap]
    ring
  have htotal : vectorDirectionCovariance μ D.β t D.s ht.le
      (fun z => spinMean D q z - spinMean D p z) q ≤
      (K + 1 : ℝ) * ((K : ℝ) * (8 * (D.N : ℝ) / (c * A ^ 2)) +
        4 * (D.N : ℝ) ^ 2 * ((q : ℝ) - p) * (1 / 2 : ℝ) ^ K) := by
    apply hsum.trans
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Fin.sum_univ_castSucc]
    exact add_le_add (by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hchain i)) hlast
  unfold vectorMeanCovarianceIncrement
  apply (div_le_iff₀ (sq_pos_of_pos hN)).mpr
  apply htotal.trans_eq
  rw [show clockMass D.N D.β D.ρ = (D.N : ℝ) * c from rfl]
  field_simp [hN.ne', hc.ne', hA.ne']

private theorem mean_covariance_increment_bound (D : Trial) (hD : MomentTrial D)
    (hmono : Monotone (expectedSelfOverlap D)) {p q : Level} (hpq : p ≤ q)
    (hq : q ∈ freeSupport D) {A : ℝ} (hA : 0 < A) (hAp : A ≤ cdf D p) :
    vectorMeanCovarianceIncrement (n := D.N) D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) p q ≤
      112 * (1 + logPlus (clockMass D.N D.β D.ρ)) ^ 2 /
        (clockMass D.N D.β D.ρ * A ^ 2) := by
  let M := clockMass D.N D.β D.ρ
  let d := (q : ℝ) - p
  let R := vectorMeanCovarianceIncrement (n := D.N) D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D) p q
  have hM := clockMass_pos D hD.2.2.1
  have hd : 0 ≤ d := sub_nonneg.mpr hpq
  have hd₁ : d ≤ 1 := by dsimp only [d]; linarith [q.property.2, p.property.1]
  have hA₁ := hAp.trans (Paper.parisiCDF_le_one D.profile.val p)
  have hdy (K : ℕ) (_ : 1 ≤ K) :
      R / 2 ≤ (K + 1 : ℝ) * (4 * K / (M * A ^ 2) + 2 * d * (1 / 2 : ℝ) ^ K) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact (dyadic_increment_bound D hD hmono hpq hq hA hAp K).trans_eq (by ring)
  have h := dyadic_residual_optimized_bound hM hA hA₁ hd hdy
  have hlog := logPlus_le_of_nonneg_le (mul_nonneg hM.le hd) (mul_le_of_le_one_right hM.le hd₁)
  have hsq : (1 + logPlus (M * d)) ^ 2 ≤ (1 + logPlus M) ^ 2 :=
    pow_le_pow_left₀ (by linarith [logPlus_nonneg (M * d)]) (add_le_add le_rfl hlog) 2
  calc
    R = 2 * (R / 2) := by ring
    _ ≤ 2 * (56 * (1 + logPlus (M * d)) ^ 2 / (M * A ^ 2)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 112 * (1 + logPlus (M * d)) ^ 2 / (M * A ^ 2) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
      (mul_nonneg hM.le (sq_nonneg _))

private theorem longitudinal_bound (hweighted : WeightedPlantedVarianceContinuumWeightedEnergyStatement)
    (D : Trial) (hD : MomentTrial D) (hmono : Monotone (expectedSelfOverlap D))
    (q : Level) (hq : q ∈ freeSupport D) :
    longitudinal D q ≤ 928 * (1 + logPlus (clockMass D.N D.β D.ρ)) ^ 2 /
      (clockMass D.N D.β D.ρ * cdf D q ^ 2) := by
  let μ := D.profile.val
  let t := oldTime D
  let M := clockMass D.N D.β D.ρ
  let L := 1 + logPlus M
  let v := cdf D q - D.s
  let x := cdf D q / 2
  let f := quantileWindowKernel μ D.s v x
  let W := quantileWindowAveraging v x
  have ht := oldTime_lt_one D hD.2.2.1
  have hM : 0 < M := clockMass_pos D hD.2.2.1
  have hα : 0 < cdf D q := D.floorRange.1.trans_le (floor_le_cdf D q)
  have hx : 0 < x := half_pos hα
  have hv : v ≤ 1 - D.s := sub_le_sub_right (Paper.parisiCDF_le_one μ q) _
  have hQ : parisiFreeQuantile μ D.s v ≤ q := by
    change parisiQuantile μ (D.s + v) ≤ (q : ℝ)
    apply (parisiQuantile_le_iff μ _ _ q.property).mpr
    have he : D.s + v = cdf D q := by dsimp only [v]; ring
    rw [he, quantileLevel_eq ⟨hα.le, Paper.parisiCDF_le_one μ q⟩]
    exact le_rfl
  have hSupport : ∀ᵐ r ∂parisiFreeMeasure μ D.s, f r ≠ 0 → r ≤ q := by
    filter_upwards [ae_quantileWindowKernel_past μ D.s v x] with r hr hfr
    exact (hr hfr).trans hQ
  have hf := measurable_quantileWindowKernel μ D.s v x
  have hb (r : Level) : |f r| ≤ 1 / x := by
    have hr := quantileWindowKernel_nonneg_le μ D.s v x hx r
    exact (abs_of_nonneg hr.1).trans_le hr.2
  have hbar := vectorMeasureWeightedScore_kernel_covariance_le_variance (n := D.N)
    μ D.s D.β t D.positiveBeta.ne' ht ⟨(floor_mem D).1.le, (floor_mem D).2⟩
    f hf (1 / x) (by positivity) hb q hSupport
  change vectorDirectionCovariance μ D.β t D.s ht.le
    (vectorMeasureKernelMean (n := D.N) μ D.s D.β t ht.le f) q / (D.N : ℝ) ^ 2 ≤ _ at hbar
  have he : vectorQuantileWindowMean (n := D.N) μ D.s D.β t v x ht.le =
      vectorMeasureKernelMean (n := D.N) μ D.s D.β t ht.le f :=
    funext (vectorQuantileWindowMean_eq_kernel μ D.s D.β t v x ht.le hv hx)
  rw [← he] at hbar
  have hcost := quantileWindowKernel_cost_bound μ D.s v x x (floor_mem D)
    D.profile.property hv hx hx (by
      have h := le_max_right (0 : ℝ) (v - x)
      dsimp only [v, x] at h ⊢
      linarith)
  have hbar' := hbar.trans ((native_weighted_variance hweighted D hD f hf (1 / x) hb).trans
    (mul_le_mul_of_nonneg_left hcost (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM.le)))
  let := quantileWindowAveraging_probability v x hx
  have hres := integrable_quantileWindowMeanCovarianceIncrement (n := D.N)
    μ D.s D.β t D.s v x ht.le hx q
  have hwin : ∀ᵐ w ∂W, w ∈ Ioc (v - x) v :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
  have havg : (∫ w, vectorMeanCovarianceIncrement (n := D.N) μ D.β t D.s ht.le
      (parisiPaddedFreeQuantile μ D.s w) q ∂W) ≤ 112 * L ^ 2 / (M * x ^ 2) := by
    have h := integral_mono_ae hres (integrable_const (112 * L ^ 2 / (M * x ^ 2))) ?_
    · simpa only [integral_const, probReal_univ, one_smul] using h
    filter_upwards [hwin] with w hw
    let p := parisiPaddedFreeQuantile μ D.s w
    have hpq : p ≤ q := by
      by_cases hw₀ : w ≤ 0
      · simpa only [p, parisiPaddedFreeQuantile, ite_eq_left hw₀] using
          (show zeroOverlap ≤ q from q.property.1)
      · simp only [p, parisiPaddedFreeQuantile, ite_eq_right hw₀]
        exact (parisiFreeQuantile_monotone μ D.s hw.2).trans hQ
    have hpx : x ≤ cdf D p := by
      have hleft : x < D.s + w := by
        have h := hw.1
        dsimp only [x, v] at h ⊢
        linarith
      by_cases hw₀ : w ≤ 0
      · exact (show x ≤ D.s by linarith).trans (floor_le_cdf D p)
      · have hw' : w ∈ Ioc (0 : ℝ) (1 - D.s) := ⟨lt_of_not_ge hw₀, hw.2.trans hv⟩
        exact hleft.le.trans (by simpa only [p, parisiPaddedFreeQuantile, ite_eq_right hw₀, cdf] using
          parisiCDF_freeQuantile_lower μ D.s ⟨(floor_mem D).1.le, (floor_mem D).2⟩ hw')
    exact mean_covariance_increment_bound D hD hmono hpq hq hx hpx
  have hsplit := vector_quantile_window_covariance_split (n := D.N)
    μ D.s D.β t D.s v x D.positiveBeta.ne' ht hx q
  have hL : 1 ≤ L ^ 2 := by dsimp only [L]; nlinarith [logPlus_nonneg M, sq_nonneg (logPlus M)]
  rw [longitudinal_eq_direction D hD.2.2.1 q]
  refine hsplit.trans ?_
  calc
    _ ≤ 2 * ((4 / M) * (1 / (x * x))) + 2 * (112 * L ^ 2 / (M * x ^ 2)) := by
      rw [mul_div_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hbar' (by norm_num))
        (mul_le_mul_of_nonneg_left havg (by norm_num))
    _ = (32 + 896 * L ^ 2) / (M * cdf D q ^ 2) := by
      dsimp only [x]
      field_simp [hM.ne', hα.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (mul_nonneg hM.le (sq_nonneg _))

private theorem one_le_logSize (N : ℕ) : 1 ≤ logSize N := by
  have h : 1 ≤ 2 + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  exact le_add_of_nonneg_right (Real.log_nonneg h)

private theorem clock_log_le (D : Trial) (hρ : 0 < D.ρ) :
    1 + logPlus (clockMass D.N D.β D.ρ) ≤ (1 + D.β ^ 2) * logSize D.N := by
  let A := 1 + D.β ^ 2
  let R := 2 + (D.N : ℝ)
  have hA : 1 ≤ A := le_add_of_nonneg_right (sq_nonneg _)
  have hR : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) D.N]
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hAR : 1 ≤ A * R := by
    simpa only [one_mul] using mul_le_mul hA hR zero_le_one hA₀.le
  have hM : clockMass D.N D.β D.ρ ≤ A * R := calc
    _ ≤ (D.N : ℝ) * D.β ^ 2 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) D.timeRange.2)
        (Nat.cast_nonneg _)
    _ ≤ R * A := mul_le_mul (by dsimp only [R]; linarith) (by dsimp only [A]; linarith)
        (sq_nonneg _) hR₀.le
    _ = _ := mul_comm _ _
  have hlog := max_le (Real.log_le_log (clockMass_pos D hρ) hM) (Real.log_nonneg hAR)
  calc
    _ ≤ 1 + Real.log (A * R) := add_le_add le_rfl hlog
    _ = 1 + Real.log A + Real.log R := by rw [Real.log_mul hA₀.ne' hR₀.ne']; ring
    _ ≤ A * (1 + Real.log R) := by
      nlinarith only [Real.log_le_sub_one_of_pos hA₀,
        mul_nonneg (sub_nonneg.mpr hA) (Real.log_nonneg hR)]
    _ = _ := rfl

private theorem cdf_tail_integral (D : Trial) (B : ℝ) (hB : 0 ≤ B)
    (f : Level → ℝ) (hf₀ : ∀ q, 0 ≤ f q)
    (hf : ∀ q ∈ freeSupport D, f q ≤ B / cdf D q ^ 2)
    (v : ℝ) (hv : 0 < v) :
    (∫ q in {q : Level | v ≤ cdf D q}, f q ∂freeMeasure D) ≤ 4 * B / v := by
  let μ := D.profile.val
  let Q := parisiOverlapQuantile μ
  let S : Set Level := {q | v ≤ cdf D q}
  let g := fun q : Level => B / cdf D q ^ 2
  let F := fun r : ℝ => 4 * B / r ^ 2
  let : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite μ D.s
  have hc : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable μ).comp measurable_subtype_coe
  have hS : MeasurableSet S := measurableSet_le measurable_const hc
  have hgm : Measurable g := measurable_const.div (hc.pow_const 2)
  have hg : Integrable g (freeMeasure D) := by
    apply (integrable_const (B / D.s ^ 2)).mono' hgm.aestronglyMeasurable
    exact .of_forall fun q => by
      change ‖B / cdf D q ^ 2‖ ≤ B / D.s ^ 2
      rw [Real.norm_of_nonneg (div_nonneg hB (sq_nonneg _))]
      exact div_le_div_of_nonneg_left hB (sq_pos_of_pos D.floorRange.1)
        (pow_le_pow_left₀ D.floorRange.1.le (floor_le_cdf D q) 2)
  have hQ : Measurable Q := parisiOverlapQuantile_measurable μ
  have hgS : Integrable (S.indicator g) ((volume.restrict (Ioc D.s 1)).map Q) :=
    hg.indicator hS
  have hgQ := (integrable_map_measure (hgm.indicator hS).aestronglyMeasurable hQ.aemeasurable).mp hgS
  have hFm : Measurable F := measurable_const.div (measurable_id.pow_const 2)
  have hpow (r : ℝ) : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_two, inv_pow]
  have hFint : IntegrableOn F (Ioi v) := by
    change Integrable F (volume.restrict (Ioi v))
    simpa only [F, hpow, div_eq_mul_inv] using
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hv).const_mul (4 * B)
  have hadd : Measurable (fun r : ℝ => v + r) := measurable_const.add measurable_id
  have hshift : (volume.restrict (Ioi (0 : ℝ))).map (fun r => v + r) =
      volume.restrict (Ioi v) := by
    have he : (fun r : ℝ => v + r) ⁻¹' Ioi v = Ioi 0 := by
      ext r
      simp
    rw [← he, ← Measure.restrict_map hadd measurableSet_Ioi, map_add_left_eq_self]
  have hFshift : IntegrableOn (fun r => F (v + r)) (Ioi (0 : ℝ)) := by
    apply (integrable_map_measure hFm.aestronglyMeasurable hadd.aemeasurable).mp
    rw [hshift]
    exact hFint
  have hsub : Ioc D.s 1 ⊆ Ioi (0 : ℝ) := fun _ hr => D.floorRange.1.trans hr.1
  calc
    _ ≤ ∫ q in S, g q ∂freeMeasure D := by
      apply integral_mono_of_nonneg (.of_forall hf₀) hg.integrableOn
      have hsupp : ∀ᵐ q ∂(freeMeasure D).restrict S, q ∈ freeSupport D :=
        ae_restrict_of_ae (freeMeasure D).support_mem_ae
      exact hsupp.mono fun q hq => hf q hq
    _ = ∫ r in Ioc D.s 1, S.indicator g (Q r) := by
      rw [← integral_indicator hS]
      change (∫ q, S.indicator g q ∂(volume.restrict (Ioc D.s 1)).map Q) = _
      rw [integral_map hQ.aemeasurable (hgm.indicator hS).aestronglyMeasurable]
    _ ≤ ∫ r in Ioc D.s 1, F (v + r) := by
      apply integral_mono_ae hgQ (hFshift.mono_set hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      change S.indicator g (Q r) ≤ F (v + r)
      by_cases hq : Q r ∈ S
      · rw [indicator_of_mem hq]
        have hr₀ : 0 < r := hsub hr
        have hc₁ : r ≤ cdf D (Q r) := le_parisiCDF_quantile μ ⟨hr₀.le, hr.2⟩
        have hc₂ : v ≤ cdf D (Q r) := hq
        have hp : 0 < (v + r) / 2 := by positivity
        calc
          _ ≤ B / ((v + r) / 2) ^ 2 :=
            div_le_div_of_nonneg_left hB (sq_pos_of_pos hp)
              (pow_le_pow_left₀ hp.le (by linarith) 2)
          _ = _ := by dsimp only [F]; rw [div_pow, div_div_eq_mul_div]; ring
      · rw [indicator_of_notMem hq]
        exact div_nonneg (by positivity) (sq_nonneg _)
    _ ≤ ∫ r in Ioi (0 : ℝ), F (v + r) := by
      exact setIntegral_mono_set hFshift (.of_forall fun r => div_nonneg (by positivity) (sq_nonneg _))
        (.of_forall fun _ hr => hsub hr)
    _ = ∫ r in Ioi v, F r := by
      rw [← hshift, integral_map hadd.aemeasurable hFm.aestronglyMeasurable]
    _ = 4 * B / v := by
      have he := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hv
      norm_num [Real.rpow_neg_one] at he
      simp only [F, div_eq_mul_inv, integral_const_mul, he]

end SKUpper

public theorem SKUpper.W.K_5_3b_logSquared_fa7a93808767.main : SKUpper.SpinMomentsBracketsStatement → SKUpper.SupportTraceStatement → SKUpper.WeightedPlantedVarianceContinuumWeightedEnergyStatement → SKUpper.EarlierDirectionCovarianceStatement → SKUpper.BandThermalTraceIdentityStatement → SKUpper.BandThermalTraceLogSquaredOfDepsStatement := by
  intro _ _ _ _ _ hspin htrace hweighted _ hthermal
  refine ⟨hthermal, ?_⟩
  intro β _
  let K := 4 + 3 * 928 * (1 + β ^ 2) ^ 2
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨4 * K, by positivity, ?_⟩
  intro D hβ hD
  have hN := hD.1
  have hρ := hD.2.2.1
  let M := SKUpper.clockMass D.N D.β D.ρ
  let B := K * SKUpper.logSize D.N ^ 2 / M
  have hM : 0 < M := SKUpper.clockMass_pos D hρ
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hK.le (sq_nonneg _)) hM.le
  have hmono := (hspin.2.2.1 D hN hρ).2.1
  have hscale :
      (1 + logPlus M) ^ 2 ≤ ((1 + β ^ 2) * SKUpper.logSize D.N) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith [logPlus_nonneg M]) _ 2
    rw [← hβ]
    exact SKUpper.clock_log_le D hρ
  have hunit : 1 ≤ SKUpper.logSize D.N ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (SKUpper.one_le_logSize D.N) 2
  have hpoint (q : SKUpper.Level) (hq : q ∈ SKUpper.freeSupport D) :
      SKUpper.longitudinal D q + SKUpper.physicalThermalSquare D q ≤ B / SKUpper.cdf D q ^ 2 := by
    have hcov := (htrace D hD q hq).2.2.2.2.2
    have hlong := SKUpper.longitudinal_bound hweighted D hD hmono q hq
    calc
      _ = SKUpper.meanCovarianceSquare D q + 3 * SKUpper.longitudinal D q := by
        rw [(hthermal D hN hρ).2 q]
        ring
      _ ≤ 4 / (M * SKUpper.cdf D q ^ 2) +
          3 * (928 * (1 + logPlus M) ^ 2 / (M * SKUpper.cdf D q ^ 2)) :=
        add_le_add hcov (mul_le_mul_of_nonneg_left hlong (by norm_num))
      _ = (4 + 3 * 928 * (1 + logPlus M) ^ 2) / (M * SKUpper.cdf D q ^ 2) := by ring
      _ ≤ (K * SKUpper.logSize D.N ^ 2) / (M * SKUpper.cdf D q ^ 2) := by
        apply div_le_div_of_nonneg_right _ (mul_nonneg hM.le (sq_nonneg _))
        calc
          _ ≤ 4 * SKUpper.logSize D.N ^ 2 + 3 * 928 * ((1 + β ^ 2) * SKUpper.logSize D.N) ^ 2 :=
            add_le_add (by linarith only [hunit]) (mul_le_mul_of_nonneg_left hscale (by norm_num))
          _ = _ := by dsimp only [K]; ring
      _ = _ := by rw [show B = K * SKUpper.logSize D.N ^ 2 / M from rfl, div_div]
  refine ⟨?_, ?_⟩
  · intro q hq
    refine (hpoint q hq).trans ?_
    dsimp only [B]
    rw [div_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hK]) (sq_nonneg _))
      (mul_nonneg hM.le (sq_nonneg _))
  · intro v hv
    have hn (q : SKUpper.Level) : 0 ≤ SKUpper.longitudinal D q + SKUpper.physicalThermalSquare D q :=
      add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    refine (SKUpper.cdf_tail_integral D B hB _ hn hpoint v hv).trans_eq ?_
    dsimp only [B]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

end
