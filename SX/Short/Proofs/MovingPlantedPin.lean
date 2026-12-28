module
public import SX.Short.Statements.MovingKernel
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
public import UOrderedPin
public import UShortFullRank

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp.UpperFlank
open scoped ENNReal

private abbrev cdfLt (D : Trial) (c : ℝ) : Set Level := {q : Level | SKUpper.cdf D q < c}

private abbrev cdfBand (D : Trial) (t u : ℝ) : Set Level :=
  {q : Level | t ≤ SKUpper.cdf D q ∧ SKUpper.cdf D q < u}

private abbrev cdfGe (D : Trial) (c : ℝ) : Set Level := {q : Level | c ≤ SKUpper.cdf D q}

private theorem atom_free_of_clock (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (q : Level) : freeMeasure D {q} = 0 := by
  obtain ⟨_, _, _, ⟨e, he⟩, strict, _⟩ := clock
  have hm : Measurable (varianceMap D) := by
    have h : (varianceMap D) = e := (funext he).symm
    rw [h]
    exact e.continuous.measurable
  have ha := mass.2.2.2.2.2.1 (varianceMap D q)
  rw [imageFreeMeasure, Measure.map_apply hm (measurableSet_singleton _)] at ha
  have hs : varianceMap D ⁻¹' {varianceMap D q} = {q} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, strict.injective.eq_iff]
  rwa [hs] at ha

private theorem cdf_contOn_of_mass (D : Trial) (mass : VarianceClockMassTransport D) :
    ContinuousOn (SKUpper.cdf D) (Icc (0:ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact mass.2.2.2.1

private theorem cdf_measurable (D : Trial) : Measurable (fun q : Level => SKUpper.cdf D q) :=
  (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe

private theorem rank_mass (D : Trial) (hzero : SKUpper.cdf D 0 = D.s)
    (hcont : ContinuousOn (SKUpper.cdf D) (Icc (0:ℝ) 1)) (T : Set ℝ) (hT : MeasurableSet T) :
    freeMeasure D (fullFreeRank D ⁻¹' T) = volume (T ∩ Ioo 0 (1 - D.s)) := by
  have hm := fullFreeRank_push D hzero hcont
  rw [← Measure.map_apply (fullFreeRank_measurable D) hT, hm, freeRanks,
    Measure.restrict_apply hT]

private theorem band_le (D : Trial) (hzero : SKUpper.cdf D 0 = D.s)
    (hcont : ContinuousOn (SKUpper.cdf D) (Icc (0:ℝ) 1)) (t u : ℝ) :
    freeMeasure D (cdfBand D t u) ≤ ENNReal.ofReal (u - t) := by
  have hset : cdfBand D t u = fullFreeRank D ⁻¹' Ico (t - D.s) (u - D.s) := by
    ext q
    simp only [cdfBand, fullFreeRank, mem_preimage, mem_Ico, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  rw [hset, rank_mass D hzero hcont _ measurableSet_Ico]
  calc volume (Ico (t - D.s) (u - D.s) ∩ Ioo 0 (1 - D.s))
      ≤ volume (Ico (t - D.s) (u - D.s)) := measure_mono inter_subset_left
    _ = ENNReal.ofReal (u - t) := by
      rw [Real.volume_Ico]
      congr 1
      ring

private theorem low_le (D : Trial) (hzero : SKUpper.cdf D 0 = D.s)
    (hcont : ContinuousOn (SKUpper.cdf D) (Icc (0:ℝ) 1)) (u : ℝ) :
    freeMeasure D (cdfLt D u) ≤ ENNReal.ofReal u := by
  have hs : 0 < D.s := D.floorRange.1
  have hset : cdfLt D u = fullFreeRank D ⁻¹' Iio (u - D.s) := by
    ext q
    simp only [cdfLt, fullFreeRank, mem_preimage, mem_Iio, Set.mem_ofPred_eq]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  rw [hset, rank_mass D hzero hcont _ measurableSet_Iio]
  calc volume (Iio (u - D.s) ∩ Ioo 0 (1 - D.s))
      ≤ volume (Ioo 0 (u - D.s)) := by
        apply measure_mono
        intro w hw
        exact ⟨hw.2.1, hw.1⟩
    _ = ENNReal.ofReal (u - D.s - 0) := Real.volume_Ioo
    _ ≤ ENNReal.ofReal u := ENNReal.ofReal_le_ofReal (by linarith)

private theorem top_null (D : Trial) (hzero : SKUpper.cdf D 0 = D.s)
    (hcont : ContinuousOn (SKUpper.cdf D) (Icc (0:ℝ) 1)) :
    freeMeasure D (cdfGe D 1) = 0 := by
  have hset : cdfGe D 1 = fullFreeRank D ⁻¹' Ici (1 - D.s) := by
    ext q
    simp only [cdfGe, fullFreeRank, mem_preimage, mem_Ici, Set.mem_ofPred_eq]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  have hempty : Ici (1 - D.s) ∩ Ioo 0 (1 - D.s) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    have h1 : 1 - D.s ≤ w := hw.1
    have h2 : w < 1 - D.s := hw.2.2
    linarith
  rw [hset, rank_mass D hzero hcont _ measurableSet_Ici, hempty, measure_empty]

private theorem ae_cdf_lt_one (D : Trial) (hzero : SKUpper.cdf D 0 = D.s)
    (hcont : ContinuousOn (SKUpper.cdf D) (Icc (0:ℝ) 1)) :
    ∀ᵐ q : Level ∂freeMeasure D, SKUpper.cdf D q < 1 := by
  rw [ae_iff]
  have h := top_null D hzero hcont
  have hc : {q : Level | ¬ SKUpper.cdf D q < 1} = cdfGe D 1 := by
    ext q
    simp only [cdfGe, Set.mem_ofPred_eq, not_lt]
  rw [hc]
  exact h

private theorem ae_interior_support (D : Trial) (hatom : ∀ q : Level, freeMeasure D {q} = 0) :
    ∀ᵐ q ∂freeMeasure D, q ∈ freeSupport D ∧ q ∈ physicalInterior := by
  have hsup : ∀ᵐ q ∂freeMeasure D, q ∈ freeSupport D := by
    rw [ae_iff]
    exact Measure.measure_compl_support
  have h0 : ∀ᵐ q ∂freeMeasure D, q ≠ 0 := by
    rw [ae_iff]
    simpa using hatom 0
  have h1 : ∀ᵐ q ∂freeMeasure D, q ≠ 1 := by
    rw [ae_iff]
    simpa using hatom 1
  filter_upwards [hsup, h0, h1] with q hq hq0 hq1
  refine ⟨hq, ?_⟩
  show (0:ℝ) < q ∧ (q:ℝ) < 1
  exact ⟨lt_of_le_of_ne q.2.1 (fun h => hq0 (Subtype.ext h.symm)),
    lt_of_le_of_ne q.2.2 (fun h => hq1 (Subtype.ext h))⟩

private theorem ind_diff (f : Level → ℝ) (τ : ℕ → ℝ) (hτ : Monotone τ) (k : ℕ)
    (h : Level → ℝ) (q : Level) :
    {p : Level | τ k ≤ f p ∧ f p < τ (k+1)}.indicator h q =
      {p : Level | τ k ≤ f p}.indicator h q - {p : Level | τ (k+1) ≤ f p}.indicator h q := by
  have hk : τ k ≤ τ (k+1) := hτ (Nat.le_succ k)
  by_cases hA : τ k ≤ f q
  · by_cases hB : f q < τ (k+1)
    · have hC : ¬ τ (k+1) ≤ f q := not_le.mpr hB
      simp [hA, hB, hC]
    · have hC : τ (k+1) ≤ f q := not_lt.mp hB
      simp [hA, hB, hC]
  · have hC : ¬ τ (k+1) ≤ f q := fun h' => hA (hk.trans h')
    simp [hA, hC]

private theorem tail_identity (f : Level → ℝ) (τ : ℕ → ℝ) (hτ : Monotone τ) (h : Level → ℝ)
    (q : Level) (K : ℕ) :
    h q - {p : Level | f p < τ 0}.indicator h q -
        ∑ k ∈ Finset.range K, {p : Level | τ k ≤ f p ∧ f p < τ (k+1)}.indicator h q =
      {p : Level | τ K ≤ f p}.indicator h q := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero]
    by_cases hA : τ 0 ≤ f q
    · simp [hA, not_lt.mpr hA]
    · simp [hA, not_le.mp hA]
  | succ n ih =>
    rw [Finset.sum_range_succ, ind_diff f τ hτ n h q]
    linarith

private theorem band_decomp (f : Level → ℝ) (τ : ℕ → ℝ) (hτ : Monotone τ) (K : ℕ)
    (h : Level → ℝ) (q : Level) (hq : f q < τ K) :
    h q = {p : Level | f p < τ 0}.indicator h q +
      ∑ k ∈ Finset.range K, {p : Level | τ k ≤ f p ∧ f p < τ (k+1)}.indicator h q := by
  have h1 := tail_identity f τ hτ h q K
  have h2 : {p : Level | τ K ≤ f p}.indicator h q = 0 := by
    simp [not_le.mpr hq]
  linarith

private theorem cs21 (x : ℝ) (y : ℕ → ℝ) :
    (x + ∑ k ∈ Finset.range 20, y k) ^ 2 ≤
      21 * (x ^ 2 + ∑ k ∈ Finset.range 20, (y k) ^ 2) := by
  let c : ℕ → ℝ := fun i => if i = 0 then x else y (i - 1)
  have h1 : ∑ i ∈ Finset.range 21, c i = x + ∑ k ∈ Finset.range 20, y k := by
    rw [Finset.sum_range_succ']
    simp [c, add_comm]
  have h2 : ∑ i ∈ Finset.range 21, (c i) ^ 2 = x ^ 2 + ∑ k ∈ Finset.range 20, (y k) ^ 2 := by
    rw [Finset.sum_range_succ']
    simp [c, add_comm]
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.range 21) (f := c)
  rw [h1, h2, Finset.card_range] at h3
  push_cast at h3
  exact h3

private theorem memLp_piece (D : Trial) (η : Measure Level) [IsFiniteMeasure η] (a : Level → ℝ)
    (ha : Measurable a) (hB : ∀ q, |a q| ≤ 1) :
    MemLp (fun p => ∫ q, a q * rawPlanted D q p ∂η) 2 (physicalLaw D) := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  exact (planted_weightedAverage_bdd D η ha zero_le_one hB).mono_exponent le_top

private theorem band_pin (D : Trial) (hD : MomentTrial D)
    (hatom : ∀ q : Level, freeMeasure D {q} = 0)
    (hzero : SKUpper.cdf D 0 = D.s)
    (hcont : ContinuousOn (SKUpper.cdf D) (Icc (0:ℝ) 1))
    (a : Level → ℝ) (ha : Measurable a) (hB : ∀ q, |a q| ≤ 1)
    {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    (∫ p, (∫ q, a q * rawPlanted D q p ∂(freeMeasure D).restrict (cdfBand D t u)) ^ 2
        ∂physicalLaw D) ≤
      16 / (SKUpper.clockMass D.N D.β D.ρ * t) * (u - t) := by
  have hS' : MeasurableSet (cdfBand D t u) :=
    (measurableSet_le measurable_const (cdf_measurable D)).inter
      (measurableSet_lt (cdf_measurable D) measurable_const)
  have hm : ((freeMeasure D).restrict (cdfBand D t u)).real univ ≤ u - t := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) (band_le D hzero hcont t u)
  have hS : ∀ᵐ q ∂(freeMeasure D).restrict (cdfBand D t u), q ∈ pinCarrier D t := by
    filter_upwards [ae_restrict_of_ae (ae_interior_support D hatom), ae_restrict_mem hS']
      with q hq hqB
    simp only [pinCarrier, mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨hq.1, hq.2, hqB.1⟩
  have hpin := planted_submeasure_pin D hD ht zero_le_one (Measure.restrict_le_self) hS ha hB
  have hMnn : 0 ≤ SKUpper.clockMass D.N D.β D.ρ := by
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hD.2.2.1.le)
  refine hpin.trans ?_
  rw [one_pow, one_mul]
  have hnn : 0 ≤ 16 / (SKUpper.clockMass D.N D.β D.ρ * t) :=
    div_nonneg (by norm_num) (mul_nonneg hMnn ht.le)
  exact mul_le_mul_of_nonneg_left hm hnn

private theorem band_num (M X t : ℝ) (hX0 : 0 < X) (ht : 0 < t) (hM : X ^ (30:ℤ) ≤ M) :
    16 / (M * t) * (t * X - t) ≤ 16 * X / X ^ (30:ℤ) := by
  have hM0 : 0 < X ^ (30:ℤ) := zpow_pos hX0 _
  have hMpos : 0 < M := lt_of_lt_of_le hM0 hM
  have h1 : 16 / (M * t) * (t * X - t) ≤ 16 * X / M := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hMpos ht) hMpos]
    nlinarith [mul_pos hMpos ht]
  exact h1.trans (div_le_div_of_nonneg_left (by linarith) hM0 hM)

private theorem poly_key (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1/100000) :
    21 * (16 * (y ^ 20) ^ 2 + 20 * (16 * y ^ 29)) ≤ (y ^ 14 / 2) ^ 2 := by
  have h12 : y ^ 12 ≤ y := pow_le_of_le_one hy0.le (by linarith) (by norm_num)
  have hy28 : 0 ≤ y ^ 28 := by positivity
  calc 21 * (16 * (y ^ 20) ^ 2 + 20 * (16 * y ^ 29))
      = y ^ 28 * (21 * (16 * y ^ 12 + 320 * y)) := by ring
    _ ≤ y ^ 28 * (21 * (16 * y + 320 * y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hy28
    _ = y ^ 28 * (7056 * y) := by ring
    _ ≤ y ^ 28 * (1/4) := mul_le_mul_of_nonneg_left (by linarith) hy28
    _ = (y ^ 14 / 2) ^ 2 := by ring

private theorem final_numeric (X : ℝ) (hX : (100000:ℝ) ≤ X) :
    21 * (16 * (X ^ (-20:ℤ)) ^ 2 + 20 * (16 * X / X ^ (30:ℤ))) ≤ (X ^ (-14:ℤ) / 2) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have e20 : X ^ (-20:ℤ) = (X⁻¹) ^ 20 := by
    rw [zpow_neg, zpow_ofNat, inv_pow]
  have e14 : X ^ (-14:ℤ) = (X⁻¹) ^ 14 := by
    rw [zpow_neg, zpow_ofNat, inv_pow]
  have e30 : X ^ (30:ℤ) = X ^ 30 := zpow_ofNat X 30
  have hdiv : 16 * X / X ^ 30 = 16 * (X⁻¹) ^ 29 := by
    field_simp
  have hy1 : X⁻¹ ≤ 1/100000 := by
    have := inv_anti₀ (by norm_num : (0:ℝ) < 100000) hX
    norm_num at this ⊢
    exact this
  rw [e20, e14, e30, hdiv]
  exact poly_key X⁻¹ (inv_pos.mpr hX0) hy1

private noncomputable def lowP (D : Trial) (a : Level → ℝ) (t : ℝ) (p : Sample D) : ℝ :=
  ∫ q, a q * rawPlanted D q p ∂(freeMeasure D).restrict (cdfLt D t)

private noncomputable def bandP (D : Trial) (a : Level → ℝ) (t u : ℝ) (p : Sample D) : ℝ :=
  ∫ q, a q * rawPlanted D q p ∂(freeMeasure D).restrict (cdfBand D t u)

private theorem main_bound (D : Trial) (hD : MomentTrial D)
    (hatom : ∀ q : Level, freeMeasure D {q} = 0)
    (hzero : SKUpper.cdf D 0 = D.s)
    (hcont : ContinuousOn (SKUpper.cdf D) (Icc (0:ℝ) 1))
    (X : ℝ) (hX : (100000:ℝ) ≤ X)
    (hM : X ^ (30:ℤ) ≤ SKUpper.clockMass D.N D.β D.ρ)
    (a : Level → ℝ) (ha : Measurable a) (hB : ∀ q, |a q| ≤ 1) :
    MemLp (fun p => ∫ q, a q * rawPlanted D q p ∂freeMeasure D) 2 (physicalLaw D) ∧
      (∫ p, (∫ q, a q * rawPlanted D q p ∂freeMeasure D) ^ 2 ∂physicalLaw D) ≤
        (X ^ (-14:ℤ) / 2) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hcdfm := cdf_measurable D
  obtain ⟨τ, hτpos, hτsucc, hτ20, hτ0⟩ : ∃ τ : ℕ → ℝ, (∀ k, 0 < τ k) ∧
      (∀ k, τ (k+1) = τ k * X) ∧ τ 20 = 1 ∧ τ 0 = X ^ (-20:ℤ) := by
    refine ⟨fun k => X ^ ((k:ℤ) - 20), fun k => zpow_pos hX0 _, fun k => ?_, ?_, ?_⟩
    · show X ^ (((k+1:ℕ):ℤ) - 20) = X ^ ((k:ℤ) - 20) * X
      rw [show ((k+1:ℕ):ℤ) - 20 = ((k:ℤ) - 20) + 1 by push_cast; ring,
        zpow_add_one₀ hX0.ne']
    · show X ^ (((20:ℕ):ℤ) - 20) = 1
      norm_num
    · show X ^ (((0:ℕ):ℤ) - 20) = X ^ (-20:ℤ)
      norm_num
  have : IsProbabilityMeasure (physicalLaw D) :=
    SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have : IsFiniteMeasure (freeMeasure D) := by
    unfold freeMeasure
    infer_instance
  have hτmono : Monotone τ := by
    refine monotone_nat_of_le_succ (fun k => ?_)
    rw [hτsucc k]
    nlinarith [hτpos k]
  have hLowM : MeasurableSet (cdfLt D (τ 0)) :=
    measurableSet_lt hcdfm measurable_const
  have hBandM : ∀ k : ℕ, MeasurableSet (cdfBand D (τ k) (τ (k+1))) := fun k =>
    (measurableSet_le measurable_const hcdfm).inter (measurableSet_lt hcdfm measurable_const)
  have hYm : ∀ p : Sample D, Measurable (fun q : Level => rawPlanted D q p) := fun p =>
    @Measurable.of_uncurry_right Level (Sample D) ℝ _ _ _ (rawPlanted D) (rawPlanted_joint D) p
  have hbound : ∀ p q, ‖a q * rawPlanted D q p‖ ≤ 4 := by
    intro p q
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hB q) (rawPlanted_bound D q p) (abs_nonneg _) zero_le_one).trans_eq
      (by norm_num)
  have hint : ∀ p : Sample D,
      Integrable (fun q => a q * rawPlanted D q p) (freeMeasure D) := fun p =>
    Integrable.of_bound (ha.mul (hYm p)).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun q => hbound p q)

  have hdec : ∀ p : Sample D,
      (∫ q, a q * rawPlanted D q p ∂freeMeasure D) =
        lowP D a (τ 0) p + ∑ k ∈ Finset.range 20, bandP D a (τ k) (τ (k+1)) p := by
    intro p
    unfold lowP bandP
    have hae : ∀ᵐ q ∂freeMeasure D, a q * rawPlanted D q p =
        (cdfLt D (τ 0)).indicator (fun q => a q * rawPlanted D q p) q +
          ∑ k ∈ Finset.range 20,
            (cdfBand D (τ k) (τ (k+1))).indicator (fun q => a q * rawPlanted D q p) q := by
      filter_upwards [ae_cdf_lt_one D hzero hcont] with q hq
      have hq' : SKUpper.cdf D q < τ 20 := by rw [hτ20]; exact hq
      exact band_decomp (fun q => SKUpper.cdf D q) τ hτmono 20
        (fun q => a q * rawPlanted D q p) q hq'
    rw [integral_congr_ae hae, integral_add ((hint p).indicator hLowM)
      (integrable_finsetSum _ fun k _ => (hint p).indicator (hBandM k)),
      integral_finsetSum _ fun k _ => (hint p).indicator (hBandM k)]
    congr 1
    · exact integral_indicator hLowM
    · exact Finset.sum_congr rfl fun k _ => integral_indicator (hBandM k)

  have hlow_bd : ∀ p : Sample D, |lowP D a (τ 0) p| ≤ 4 * τ 0 := by
    intro p
    unfold lowP
    have h1 := norm_integral_le_of_norm_le_const (μ := (freeMeasure D).restrict (cdfLt D (τ 0)))
      (C := 4) (Filter.Eventually.of_forall fun q => hbound p q)
    have h2 : ((freeMeasure D).restrict (cdfLt D (τ 0))).real univ ≤ τ 0 := by
      rw [measureReal_def, Measure.restrict_apply_univ]
      exact ENNReal.toReal_le_of_le_ofReal (hτpos 0).le (low_le D hzero hcont (τ 0))
    rw [Real.norm_eq_abs] at h1
    linarith
  have hLi : Integrable (fun p => lowP D a (τ 0) p ^ 2) (physicalLaw D) := by
    have hm : MemLp (lowP D a (τ 0)) 2 (physicalLaw D) := by
      unfold lowP
      exact memLp_piece D _ a ha hB
    exact hm.integrable_sq
  have hlow_sq : ∫ p, lowP D a (τ 0) p ^ 2 ∂physicalLaw D ≤ 16 * (τ 0) ^ 2 := by
    have hpt : ∀ p, lowP D a (τ 0) p ^ 2 ≤ (4 * τ 0) ^ 2 := fun p => by
      have h := hlow_bd p
      calc lowP D a (τ 0) p ^ 2 = |lowP D a (τ 0) p| ^ 2 := (sq_abs _).symm
        _ ≤ (4 * τ 0) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    calc ∫ p, lowP D a (τ 0) p ^ 2 ∂physicalLaw D ≤ ∫ _p, (4 * τ 0) ^ 2 ∂physicalLaw D :=
          integral_mono hLi (integrable_const _) hpt
      _ = 16 * (τ 0) ^ 2 := by
          rw [integral_const]
          simp only [probReal_univ, one_smul]
          ring

  have hband_bd : ∀ k : ℕ, ∫ p, bandP D a (τ k) (τ (k+1)) p ^ 2 ∂physicalLaw D ≤
      16 * X / X ^ (30:ℤ) := by
    intro k
    have h1 := band_pin D hD hatom hzero hcont a ha hB (hτpos k) (hτmono (Nat.le_succ k))
    refine h1.trans ?_
    rw [hτsucc k]
    exact band_num _ X (τ k) hX0 (hτpos k) hM
  have hcs : ∀ p : Sample D, (∫ q, a q * rawPlanted D q p ∂freeMeasure D) ^ 2 ≤
      21 * (lowP D a (τ 0) p ^ 2 + ∑ k ∈ Finset.range 20, bandP D a (τ k) (τ (k+1)) p ^ 2) := by
    intro p
    rw [hdec p]
    exact cs21 _ (fun k => bandP D a (τ k) (τ (k+1)) p)
  have hBi : ∀ k : ℕ, Integrable (fun p => bandP D a (τ k) (τ (k+1)) p ^ 2) (physicalLaw D) := by
    intro k
    have hm : MemLp (bandP D a (τ k) (τ (k+1))) 2 (physicalLaw D) := by
      unfold bandP
      exact memLp_piece D _ a ha hB
    exact hm.integrable_sq
  have hSi : Integrable (fun p => ∑ k ∈ Finset.range 20, bandP D a (τ k) (τ (k+1)) p ^ 2)
      (physicalLaw D) := integrable_finsetSum _ fun k _ => hBi k
  have hFi : Integrable (fun p => 21 * (lowP D a (τ 0) p ^ 2 +
      ∑ k ∈ Finset.range 20, bandP D a (τ k) (τ (k+1)) p ^ 2)) (physicalLaw D) :=
    (hLi.add hSi).const_mul 21
  have hF2 : MemLp (fun p => ∫ q, a q * rawPlanted D q p ∂freeMeasure D) 2 (physicalLaw D) :=
    memLp_piece D _ a ha hB
  refine ⟨hF2, ?_⟩
  have hsum : ∑ k ∈ Finset.range 20, ∫ p, bandP D a (τ k) (τ (k+1)) p ^ 2 ∂physicalLaw D ≤
      ∑ _k ∈ Finset.range 20, 16 * X / X ^ (30:ℤ) :=
    Finset.sum_le_sum fun k _ => hband_bd k
  have hsum' : ∑ _k ∈ Finset.range 20, 16 * X / X ^ (30:ℤ) = 20 * (16 * X / X ^ (30:ℤ)) := by
    norm_num [Finset.sum_const]
  calc ∫ p, (∫ q, a q * rawPlanted D q p ∂freeMeasure D) ^ 2 ∂physicalLaw D
      ≤ ∫ p, 21 * (lowP D a (τ 0) p ^ 2 +
          ∑ k ∈ Finset.range 20, bandP D a (τ k) (τ (k+1)) p ^ 2) ∂physicalLaw D :=
        integral_mono (hF2.integrable_sq) hFi hcs
    _ = 21 * (∫ p, lowP D a (τ 0) p ^ 2 ∂physicalLaw D +
          ∑ k ∈ Finset.range 20, ∫ p, bandP D a (τ k) (τ (k+1)) p ^ 2 ∂physicalLaw D) := by
        rw [integral_const_mul, integral_add hLi hSi, integral_finsetSum _ fun k _ => hBi k]
    _ ≤ 21 * (16 * (τ 0) ^ 2 + 20 * (16 * X / X ^ (30:ℤ))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [← hsum']
        exact add_le_add hlow_sq hsum
    _ = 21 * (16 * (X ^ (-20:ℤ)) ^ 2 + 20 * (16 * X / X ^ (30:ℤ))) := by
        rw [hτ0]
    _ ≤ (X ^ (-14:ℤ) / 2) ^ 2 := final_numeric X hX

public theorem MovingPlantedPin : SKSharp.MovingPlantedPinStatement := by
  intro s
  filter_upwards [eventually_ge_atTop (10 ^ 250 : ℕ)] with n hn
  intro x a ha hB
  dsimp only
  have hN : x.D.N = n := x.time.1
  have hρeq : x.D.ρ = x.ρ := x.time.2.2.1
  have hβ : 1 < x.D.β := by
    show 1 < x.O.β
    rw [x.time.2.1]
    exact s.beta
  have hN2 : 2 ≤ x.D.N := by
    rw [hN]
    exact x.size
  have hρ0 : 0 < x.D.ρ := by
    have hρ0' : 0 ≤ x.D.ρ := by
      rw [hρeq]
      exact le_trans (sq_nonneg _) x.hρ
    rcases hρ0'.lt_or_eq with h | h
    · exact h
    · have hA : (16:ℝ) ≤ x.D.ρ / hardStart x.D.N := x.geometry.1
      rw [← h, zero_div] at hA
      norm_num at hA
  have hD : MomentTrial x.D :=
    ⟨hN2, hβ, hρ0, (SKUpper.Marked.trialPenalizedSlopeV4.1 x.D _ x.penalty).2⟩
  have clock : VarianceClockGeometry x.D := x.geometry.2.1
  have mass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hatom : ∀ q : Level, freeMeasure x.D {q} = 0 := atom_free_of_clock x.D clock mass
  have hcont : ContinuousOn (SKUpper.cdf x.D) (Icc (0:ℝ) 1) := cdf_contOn_of_mass x.D mass
  have hzero : SKUpper.cdf x.D 0 = x.D.s := freeCDF_zero x.D (hatom 0)
  have hn0 : (0:ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast this
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (n:ℝ) ^ (1/50:ℝ) := ⟨_, rfl⟩
  have hXpos : 0 < X := by
    rw [hXdef]
    exact Real.rpow_pos_of_pos hn0 _
  have hXn : X ^ (50:ℕ) = (n:ℝ) := by
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hX1 : (100000:ℝ) ≤ X := by
    have h1 : (100000:ℝ) ^ 50 ≤ (n:ℝ) := by
      have h10 : (100000:ℝ) ^ 50 = (10:ℝ) ^ 250 := by norm_num
      rw [h10]
      exact_mod_cast hn
    have h2 : (100000:ℝ) ^ 50 ≤ X ^ 50 := by
      rw [hXn]
      exact h1
    exact (pow_le_pow_iff_left₀ (by norm_num) hXpos.le (by norm_num)).1 h2
  have hX20 : X ^ (20:ℕ) = (n:ℝ) ^ (2/5:ℝ) := by
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hHS : hardStart x.D.N = (X ^ (20:ℕ))⁻¹ := by
    rw [hN, hX20, ← Real.rpow_neg hn0.le]
    unfold hardStart endpointWidth
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hMX : X ^ (30:ℤ) ≤ SKUpper.clockMass x.D.N x.D.β x.D.ρ := by
    have hβ2 : 1 ≤ x.D.β ^ 2 := by nlinarith [hβ]
    have hpos : 0 < (X ^ (20:ℕ))⁻¹ := by positivity
    have hHSρ : hardStart x.D.N ≤ x.D.ρ := by
      rw [hN, hρeq]
      exact x.hρ
    have hρ' : (X ^ (20:ℕ))⁻¹ ≤ x.D.ρ := by
      rw [← hHS]
      exact hHSρ
    have hβρ : (X ^ (20:ℕ))⁻¹ ≤ x.D.β ^ 2 * x.D.ρ := by
      nlinarith
    have hNX : ((x.D.N : ℕ) : ℝ) = X ^ (50:ℕ) := by
      rw [hN, hXn]
    have h30 : X ^ (30:ℤ) = X ^ (50:ℕ) * (X ^ (20:ℕ))⁻¹ := by
      rw [show (30:ℤ) = ((30:ℕ):ℤ) by norm_num, zpow_natCast]
      field_simp
    rw [h30, SKUpper.clockMass, SKUpper.fieldSpeed, hNX]
    exact mul_le_mul_of_nonneg_left hβρ (by positivity)
  have hNr : x.r = (n:ℝ) ^ (-(1/5:ℝ)) := by
    show SKSharp.radius x.D.N = _
    unfold SKSharp.radius
    rw [hN]
  have hrX : x.r ^ (7/5:ℝ) = X ^ (-14:ℤ) := by
    rw [hNr, hXdef, ← Real.rpow_mul hn0.le, ← Real.rpow_intCast, ← Real.rpow_mul hn0.le]
    congr 1
    norm_num
  have hmain := main_bound x.D hD hatom hzero hcont X hX1 hMX a ha hB
  rw [hrX]
  exact hmain

end SKSharp.Short.Proofs
