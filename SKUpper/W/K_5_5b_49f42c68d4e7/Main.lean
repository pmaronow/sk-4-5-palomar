module
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Statements.II.MeanBinTails
public import SKUpper.Statements.II.HighTail
public import SKUpper.Statements.II.SupportTrace
public import SKUpper.Statements.II.MomentTailGoals

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open QuantitativePaper QuantitativeFollowup

namespace SKUpper

set_option maxHeartbeats 1500000

private theorem integrable_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {c : ℝ} (hf : Measurable f)
    (hb : ∀ᵐ z ∂μ, 0 ≤ f z ∧ f z ≤ c) : Integrable f μ :=
  (integrable_const c).mono' hf.aestronglyMeasurable
    (hb.mono fun _ hz => (Real.norm_of_nonneg hz.1).symm ▸ hz.2)

private theorem integral_cover {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (I : Finset ι) (s : ι → Set Ω) (hs : ∀ i ∈ I, MeasurableSet (s i))
    (hc : ∀ᵐ x ∂μ, ∃ i ∈ I, x ∈ s i) :
    (∫ x, f x ∂μ) ≤ ∑ i ∈ I, ∫ x in s i, f x ∂μ := by
  classical
  have hi (i) (h : i ∈ I) : Integrable ((s i).indicator f) μ := hf.indicator (hs i h)
  calc
    _ ≤ ∫ x, ∑ i ∈ I, (s i).indicator f x ∂μ := by
      apply integral_mono_ae hf (integrable_finsetSum I hi)
      filter_upwards [hc] with x ⟨i, hi, hx⟩
      calc
        f x = (s i).indicator f x := (indicator_of_mem hx f).symm
        _ ≤ _ := Finset.single_le_sum (fun j _ => indicator_nonneg (fun x _ => hn x) _) hi
    _ = _ := by
      rw [integral_finsetSum I hi]
      exact Finset.sum_congr rfl fun i h => integral_indicator (hs i h)

private def cubeDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (y : ℝ) : ℝ :=
  3 * y^2 * μ.real {z | y < f z}

private theorem cubeDensity_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (cubeDensity μ f) volume a b := by
  have hm : Antitone (fun y : ℝ => μ.real {z | y < f z}) :=
    fun y w hyw => measureReal_mono fun z (hz : w < f z) => hyw.trans_lt hz
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  have hf : Measurable (cubeDensity μ f) :=
    (measurable_const.mul (measurable_id.pow_const 2)).mul hm.measurable
  apply integrable_bounded (c := 3 * b^2 * μ.real univ) hf
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
    with y hy
  unfold cubeDensity
  refine ⟨by positivity, mul_le_mul ?_ (measureReal_mono (subset_univ _))
    measureReal_nonneg (by positivity)⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans hy.1.le) hy.2 2) (by norm_num)

private theorem cube_layer_cake {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ z, f z ≤ 2) (hn : ∀ z, 0 ≤ f z) :
    (∫ z, f z^3 ∂μ) = ∫ y in (0:ℝ)..2, cubeDensity μ f y := by
  let S := {p : Ω × ℝ | p.2 < f p.1}
  let g : Ω × ℝ → ℝ := S.indicator (fun p => 3 * p.2^2)
  let ν := volume.restrict (Ioc (0:ℝ) 2)
  have hS : MeasurableSet S := measurableSet_lt measurable_snd (hf.comp measurable_fst)
  have hg : Measurable g := (measurable_const.mul (measurable_snd.pow_const 2)).indicator hS
  have hprod : ∀ᵐ p ∂μ.prod ν, p.2 ∈ Ioc (0:ℝ) 2 :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurable_snd measurableSet_Ioc)).mpr
      (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioc)
  have hi : Integrable g (μ.prod ν) := integrable_bounded hg (c := 12) <| hprod.mono
    (fun p hp => by
      by_cases h : p ∈ S
      · rw [show g p = 3 * p.2^2 from indicator_of_mem h _]
        exact ⟨by positivity, by nlinarith [sq_nonneg p.2, mul_nonneg hp.1.le (sub_nonneg.mpr hp.2)]⟩
      · simp [g, h])
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = ∫ z, ∫ y, g (z,y) ∂ν ∂μ := by
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      change f z^3 = ∫ y, (Iio (f z)).indicator (fun y => 3 * y^2) y ∂ν
      have he : Iio (f z) ∩ Ioc (0:ℝ) 2 = Ioo 0 (f z) := by
        ext y
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans (hb z)⟩⟩
      dsimp only [ν]
      rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hn z),
        intervalIntegral.integral_const_mul, integral_pow]
      ring
    _ = ∫ y, ∫ z, g (z,y) ∂μ ∂ν := integral_integral_swap (f := fun z y => g (z,y)) hi
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      change (∫ z, {z | y < f z}.indicator (fun _ => 3 * y^2) z ∂μ) = _
      rw [integral_indicator (measurableSet_lt measurable_const hf), setIntegral_const]
      simp [cubeDensity, smul_eq_mul, mul_comm]

private theorem cube_high {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → ℝ) {a H : ℝ} (ha : 0 < a) (hH : 0 ≤ H)
    (ht : ∀ y, a ≤ y → y ≤ 2 → μ.real {z | y < f z} ≤ H / y^4) :
    (∫ y in min a 2..2, cubeDensity μ f y) ≤ 3 * H / a := by
  by_cases h : 2 ≤ a
  · rw [min_eq_right h, intervalIntegral.integral_same]
    positivity
  have hab : a ≤ 2 := le_of_not_ge h
  rw [min_eq_left hab]
  have hn : ∀ y ∈ Icc a 2, y ≠ 0 := fun y hy => (ha.trans_le hy.1).ne'
  have hi : IntervalIntegrable (fun y : ℝ => 3 * H * y^(-2 : ℤ)) volume a 2 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact continuousOn_const.mul (continuousOn_id.zpow₀ (-2 : ℤ) fun y hy => Or.inl (hn y hy))
  calc
    _ ≤ ∫ y in a..2, 3 * H * y^(-2 : ℤ) := by
      apply intervalIntegral.integral_mono_on hab (cubeDensity_integrable μ f ha.le hab) hi
      intro y hy
      calc
        cubeDensity μ f y ≤ 3 * y^2 * (H / y^4) := by
          exact mul_le_mul_of_nonneg_left (ht y hy.1 hy.2) (by positivity)
        _ = 3 * H * y^(-2 : ℤ) := by
          rw [zpow_neg, zpow_ofNat]
          field_simp [hn y hy]
    _ = 3 * H * (a⁻¹ - 2⁻¹) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [integral_zpow (n := -2)
        (Or.inr ⟨by norm_num, by rw [uIcc_of_le hab]; exact fun h => (hn 0 h) rfl⟩)]
      norm_num [zpow_neg_one]; ring
    _ ≤ 3 * H / a := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (by positivity)

private local instance (D : Trial) : IsFiniteMeasure (freeMeasure D) := by
  unfold freeMeasure
  infer_instance

private local instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability _ _ _ _ _

private local instance (D : Trial) (q : Level) : IsProbabilityMeasure (replicaLaw D q) := by
  unfold replicaLaw
  infer_instance

private theorem cdf_measurable (D : Trial) : Measurable (fun q : Level => cdf D q) :=
  (Paper.parisiCDF_monotone _).measurable.comp measurable_subtype_coe

private theorem cdf_floor (D : Trial) (q : Level) : D.s ≤ cdf D q :=
  scalarFloor_cdf_lower D.profile.property q.property.1

private theorem cdf_upper (D : Trial) (q : Level) : cdf D q ≤ 1 :=
  Paper.parisiCDF_le_one _ _

private theorem band_pos (D : Trial) (j : ℕ) : 0 < bandValue D.s j :=
  mul_pos (pow_pos (by norm_num) _) D.floorRange.1

private theorem mem_band {D : Trial} {j : ℕ} {q : Level} :
    q ∈ cdfBand D j ↔ bandValue D.s j ≤ cdf D q ∧ cdf D q < 2 * bandValue D.s j := by
  change (_ ∧ _ ∧ (_ ∨ (_ ∧ cdf D q = 1))) ↔ _
  constructor
  · rintro ⟨_, hl, hu | ⟨hu, hq⟩⟩
    · exact ⟨hl, hu⟩
    · exact ⟨hl, hq ▸ hu⟩
  · rintro ⟨hl, hu⟩
    exact ⟨hl.trans (cdf_upper D q), hl, Or.inl hu⟩

private theorem band_measurable (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  have he : cdfBand D j = {q : Level | bandValue D.s j ≤ cdf D q ∧ cdf D q < 2 * bandValue D.s j} :=
    Set.ext fun q : Level => (mem_band (q := q))
  rw [he]
  exact (measurableSet_le measurable_const (cdf_measurable D)).inter
    (measurableSet_lt (cdf_measurable D) measurable_const)

private theorem free_mass_le (D : Trial) {r : ℝ} (hr : 0 ≤ r) :
    (freeMeasure D).real {q : Level | cdf D q ≤ r} ≤ r := by
  let A := {q : Level | cdf D q ≤ r}
  let Q := freeQuantile D
  have hA : MeasurableSet A := measurableSet_le (cdf_measurable D) measurable_const
  have hQ : Measurable Q := parisiFreeQuantile_measurable _ _
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hm : (volume.restrict (Ioc (0:ℝ) (1-D.s))).map Q = freeMeasure D :=
    parisiFreeQuantile_map _ _
  have hsub : Q ⁻¹' A ∩ Ioc (0:ℝ) (1-D.s) ⊆ Ioc 0 r := by
    intro w hw
    have h := parisiCDF_freeQuantile_lower D.profile.val D.s hs hw.2
    exact ⟨hw.2.1, (le_add_of_nonneg_left hs.1).trans (h.trans hw.1)⟩
  change (freeMeasure D).real A ≤ r
  rw [Measure.real, ← hm, Measure.map_apply hQ hA, Measure.restrict_apply (hQ hA)]
  calc
    _ ≤ volume.real (Ioc 0 r) := measureReal_mono hsub (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    _ = r := by rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hr]

private theorem band_mass_le (D : Trial) (j : ℕ) :
    (freeMeasure D).real (cdfBand D j) ≤ 2 * bandValue D.s j :=
  (measureReal_mono (fun _ h => (mem_band.mp h).2.le)).trans
    (free_mass_le D (by linarith [band_pos D j]))

private theorem free_mass_univ_le (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  have h : {q : Level | cdf D q ≤ 1} = univ := eq_univ_of_forall (cdf_upper D)
  simpa only [h] using free_mass_le D (r := 1) zero_le_one

private theorem band_unbounded (s : ℝ) (hs : 0 < s) (b : ℝ) :
    ∃ j, b < bandValue s j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (b / s) (by norm_num : (1:ℝ) < 2)
  exact ⟨j, (div_lt_iff₀ hs).mp hj⟩

private theorem band_succ (s : ℝ) (j : ℕ) : bandValue s (j+1) = 2 * bandValue s j := by
  unfold bandValue
  rw [pow_succ]
  ring

private theorem exists_band (D : Trial) (q : Level) : ∃ j, q ∈ cdfBand D j := by
  have hex : ∃ j, cdf D q < 2 * bandValue D.s j := by
    obtain ⟨j, hj⟩ := band_unbounded D.s D.floorRange.1 (cdf D q)
    exact ⟨j, hj.trans (by linarith [band_pos D j])⟩
  refine ⟨Nat.find hex, mem_band.mpr ⟨?_, Nat.find_spec hex⟩⟩
  cases h : Nat.find hex with
  | zero => simpa [bandValue] using cdf_floor D q
  | succ j =>
    rw [band_succ]
    exact le_of_not_gt (Nat.find_min hex (by omega : j < Nat.find hex))

private theorem logSize_ge_one (n : ℕ) : 1 ≤ logSize n := by
  unfold logSize
  have h : 0 ≤ Real.log (2 + (n:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

private theorem large_bands (D : Trial) :
    ∃ I : Finset ℕ, (I.card:ℝ) ≤ 2 * logSize D.N ∧
      ∀ j, (D.N:ℝ)⁻¹ ≤ bandValue D.s j → bandValue D.s j ≤ 1 → j ∈ I := by
  have hex : ∃ j, (D.N:ℝ)⁻¹ ≤ bandValue D.s j :=
    (band_unbounded D.s D.floorRange.1 _).imp fun _ h => h.le
  let j₀ := Nat.find hex
  let n := (Nat.log 2 D.N).succ
  have hn : (D.N:ℝ) < (2:ℝ)^n := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)) D.N
  have hN : 0 < (D.N:ℝ) := by exact_mod_cast D.positiveSize
  have hbig : 1 < bandValue D.s (j₀ + n) := calc
    1 < (2:ℝ)^n * (D.N:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ hN, one_mul]
      exact hn
    _ ≤ bandValue D.s (j₀ + n) := by
      rw [bandValue, pow_add, mul_comm ((2:ℝ)^j₀), mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.find_spec hex) (pow_nonneg (by norm_num) _)
  refine ⟨Finset.Ico j₀ (j₀+n), ?_, ?_⟩
  · rw [Nat.card_Ico, Nat.add_sub_cancel_left]
    have hpow : (2:ℝ)^(Nat.log 2 D.N) ≤ (D.N:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 D.positiveSize.ne'
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogN := Real.log_le_log hN (show (D.N:ℝ) ≤ 2 + (D.N:ℝ) by linarith)
    have hmul := mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg (Nat.log 2 D.N))
    dsimp [n, logSize]
    push_cast
    linarith
  · intro j hj hj'
    apply Finset.mem_Ico.mpr
    refine ⟨Nat.find_min' hex hj, lt_of_not_ge fun h => ?_⟩
    have hmono : bandValue D.s (j₀+n) ≤ bandValue D.s j :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) D.floorRange.1.le
    exact (not_lt_of_ge hj') (hbig.trans_le hmono)

private theorem mean_measurable (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (continuous_vectorMeanOverlap _ _ _ _ _).measurable

private theorem centered_measurable (D : Trial) :
    Measurable (fun p : Level × Sample D => centeredSelf D p.1 p.2) :=
  (((measurable_vectorMeasureSpinMean_joint D.profile.val D.β (oldTime D) (oldTimeBound D)).norm.pow_const 2).div_const _).sub
    ((mean_measurable D).comp measurable_fst)

private theorem self_abs_le (D : Trial) (q : Level) (z : Sample D) :
    |centeredSelf D q z| ≤ 1 := by
  have h := vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β _ (oldTimeBound D) q z
  have h' := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β _ D.s (oldTimeBound D) q
  change 0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1 at h
  change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at h'
  exact abs_le.mpr ⟨by unfold centeredSelf; linarith [h.1, h'.2],
    by unfold centeredSelf; linarith [h.2, h'.1]⟩

private abbrev ReplicaSample (D : Trial) := Sample D × (Configuration D.N × Configuration D.N)

private def thermalAbs (D : Trial) (q : Level) (z : ReplicaSample D) :=
  |overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1|

private def overlapAbs (D : Trial) (q : Level) (z : ReplicaSample D) :=
  |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q|

private theorem overlap_measurable (D : Trial) :
    Measurable (fun z : ReplicaSample D => overlap D.N z.2.1 z.2.2) :=
  (measurable_of_finite (fun p : Configuration D.N × Configuration D.N =>
    overlap D.N p.1 p.2)).comp measurable_snd

private theorem thermal_measurable (D : Trial) (q : Level) : Measurable (thermalAbs D q) :=
  ((overlap_measurable D).sub
    ((measurable_vectorSelfOverlap _ _ _ _ q).comp measurable_fst)).abs

private theorem thermal_le_two (D : Trial) (q : Level) (z : ReplicaSample D) :
    thermalAbs D q z ≤ 2 := by
  have ho := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2)
  have hh := vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β _ (oldTimeBound D) q z.1
  change 0 ≤ selfOverlap D q z.1 ∧ selfOverlap D q z.1 ≤ 1 at hh
  unfold thermalAbs
  exact abs_le.mpr ⟨by linarith [ho.1, hh.2], by linarith [ho.2, hh.1]⟩

private theorem overlap_le_two (D : Trial) (q : Level) (z : ReplicaSample D) :
    overlapAbs D q z ≤ 2 := by
  have ho := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2)
  have hh := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β _ D.s (oldTimeBound D) q
  change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at hh
  unfold overlapAbs
  exact abs_le.mpr ⟨by linarith [ho.1, hh.2], by linarith [ho.2, hh.1]⟩

private theorem probability_cube_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 2) :
    (∫ x, f x^3 ∂μ) ≤ 8 := by
  calc
    _ ≤ ∫ _ : Ω, (8:ℝ) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun x => pow_nonneg (hf x).1 _)
        (integrable_const _) (ae_of_all _ fun x => by
          simpa only [show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_left₀ (hf x).1 (hf x).2 3)
    _ = _ := by simp

private theorem moment_nonneg (D : Trial) (q : Level) (test : MomentTest) :
    0 ≤ momentPower D q test 3 := by
  cases test <;> exact integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)

private theorem moment_le_eight (D : Trial) (q : Level) (test : MomentTest) :
    momentPower D q test 3 ≤ 8 := by
  cases test with
  | self => exact probability_cube_le (fun z => ⟨abs_nonneg _, (self_abs_le D q z).trans (by norm_num)⟩)
  | thermal => exact probability_cube_le (fun z => ⟨abs_nonneg _, thermal_le_two D q z⟩)
  | overlap => exact probability_cube_le (fun z => ⟨abs_nonneg _, overlap_le_two D q z⟩)

private theorem overlap_cube_le (D : Trial) (q : Level) :
    momentPower D q .overlap 3 ≤
      4 * (momentPower D q .thermal 3 + momentPower D q .self 3) := by
  let U := thermalAbs D q
  let V := fun z : Sample D => |centeredSelf D q z|
  let μ := replicaLaw D q
  have hV : Measurable V :=
    ((centered_measurable D).comp (measurable_const.prodMk measurable_id)).abs
  have hUi : Integrable (fun z => U z ^ 3) μ := integrable_bounded (c := 8)
    ((thermal_measurable D q).pow_const 3)
    (ae_of_all _ fun z => ⟨pow_nonneg (abs_nonneg _) _, by
      simpa only [show (2:ℝ)^3 = 8 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) (thermal_le_two D q z) 3⟩)
  have hVi : Integrable (fun z : ReplicaSample D => V z.1 ^ 3) μ :=
    integrable_bounded (c := 1) ((hV.comp measurable_fst).pow_const 3)
      (ae_of_all _ fun z => ⟨pow_nonneg (abs_nonneg _) _, by
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (self_abs_le D q z.1) 3⟩)
  have hmap : μ.map Prod.fst = physicalLaw D := by
    let := vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
    exact Measure.fst_compProd _ _
  have hVI : (∫ z : ReplicaSample D, V z.1^3 ∂μ) = momentPower D q .self 3 := by
    change _ = ∫ z, V z^3 ∂physicalLaw D
    rw [← hmap, integral_map measurable_fst.aemeasurable (hV.pow_const 3).aestronglyMeasurable]
  calc
    _ ≤ ∫ z : ReplicaSample D, 4 * (U z ^ 3 + V z.1 ^ 3) ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => pow_nonneg (abs_nonneg _) _)
        ((hUi.add hVi).const_mul 4)
      refine ae_of_all _ fun z => ?_
      have ht : overlapAbs D q z ≤ U z + V z.1 :=
        abs_sub_le (overlap D.N z.2.1 z.2.2) (selfOverlap D q z.1) (expectedSelfOverlap D q)
      calc
        overlapAbs D q z ^ 3 ≤ (U z + V z.1)^3 := pow_le_pow_left₀ (abs_nonneg _) ht 3
        _ ≤ _ := by
          have hp : 0 ≤ (U z + V z.1) * (U z - V z.1)^2 :=
            mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
          change (U z + V z.1)^3 ≤ 4 * (U z ^ 3 + V z.1 ^ 3)
          nlinarith only [hp]
    _ = _ := by
      rw [integral_const_mul, integral_add hUi hVi, hVI]
      rfl

private theorem tail_prod_integral {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (μ : Measure α) (ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set (α × Ω)} (hS : MeasurableSet S) {g : α × Ω → ℝ} (hg : Measurable g)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ p, 0 ≤ g p ∧ g p ≤ c) :
    (∫ p in S, g p ∂μ.prod ν) =
      ∫ q, ∫ z in Prod.mk q ⁻¹' S, g (q,z) ∂ν ∂μ := by
  rw [← integral_indicator hS, integral_prod (S.indicator g)]
  · apply integral_congr_ae
    exact ae_of_all _ fun q => integral_indicator (hS.preimage (measurable_const.prodMk measurable_id))
  · apply integrable_bounded (hg.indicator hS)
    exact ae_of_all _ fun p => by
      by_cases hp : p ∈ S
      · rw [indicator_of_mem hp]; exact hb p
      · rw [indicator_of_notMem hp]; exact ⟨le_rfl, hc⟩

private theorem measure_tail_le_square {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 2)
    {y : ℝ} (hy : 0 ≤ y) :
    y^2 * μ.real {x | y < f x} ≤ ∫ x in {x | y < f x}, f x^2 ∂μ := by
  let E := {x | y < f x}
  calc
    _ = ∫ x in E, y^2 ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _)
        (integrable_bounded (c := 4) (hf.pow_const 2)
          (ae_of_all _ fun x => ⟨sq_nonneg _, by
            simpa only [show (2:ℝ)^2 = 4 by norm_num] using
              pow_le_pow_left₀ (hb x).1 (hb x).2 2⟩))
      filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_lt measurable_const hf :
        MeasurableSet E)] with x hx
      exact pow_le_pow_left₀ hy hx.le 2

private def signedSquareTail (D : Trial) (y : ℝ) (side : Bool) (q : Level) : ℝ :=
  ∫ z in {z | y < (if side then 1 else -1) * centeredSelf D q z},
    (centeredSelf D q z)^2 ∂physicalLaw D

private theorem signed_nonneg (D : Trial) (y : ℝ) (side : Bool) (q : Level) :
    0 ≤ signedSquareTail D y side q := integral_nonneg fun _ => sq_nonneg _

private theorem signed_integrable (D : Trial) (y : ℝ) (side : Bool) :
    Integrable (signedSquareTail D y side) (freeMeasure D) := by
  let b : ℝ := if side then 1 else -1
  let S := {p : Level × Sample D | y < b * centeredSelf D p.1 p.2}
  let g := S.indicator (fun p => (centeredSelf D p.1 p.2)^2)
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_const.mul (centered_measurable D))
  have hg : Measurable g := ((centered_measurable D).pow_const 2).indicator hS
  have he (q : Level) : (∫ z, g (q,z) ∂physicalLaw D) = signedSquareTail D y side q :=
    integral_indicator (hS.preimage (measurable_const.prodMk measurable_id))
  have hm : Measurable (signedSquareTail D y side) := by
    have hfun : (fun q : Level => ∫ z, g (q,z) ∂physicalLaw D) = signedSquareTail D y side :=
      funext he
    rw [← hfun]
    exact (StronglyMeasurable.integral_prod_right (ν := physicalLaw D)
      (f := fun q z => g (q,z)) hg.stronglyMeasurable).measurable
  apply integrable_bounded (c := 1) hm
  refine ae_of_all _ fun q => ⟨signed_nonneg D y side q, ?_⟩
  rw [← he]
  calc
    _ ≤ ∫ _ : Sample D, (1:ℝ) ∂physicalLaw D := by
      apply integral_mono_of_nonneg (ae_of_all _ fun z => indicator_nonneg (fun _ _ => sq_nonneg _) _)
        (integrable_const _)
      refine ae_of_all _ fun z => ?_
      change g (q,z) ≤ 1
      by_cases h : (q,z) ∈ S
      · rw [show g (q,z) = (centeredSelf D q z)^2 from indicator_of_mem h _, ← sq_abs]
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (self_abs_le D q z) 2
      · rw [show g (q,z) = 0 from indicator_of_notMem h _]
        exact zero_le_one
    _ = 1 := by simp

private theorem signed_bin_sum (D : Trial) (j : ℕ) {y R P : ℝ}
    (hy : 0 < y) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (hm : ∀ q ∈ cdfBand D j, q ∈ freeSupport D → expectedSelfOverlap D q ∈ Icc 0 R)
    (hb : ∀ J : Set ℝ, MeasurableSet J → J.OrdConnected →
      (∀ x ∈ J, ∀ z ∈ J, |x - z| ≤ y / 4) →
      ∀ side : Bool, (∫ q in cdfBand D j ∩ expectedSelfOverlap D ⁻¹' J,
        signedSquareTail D y side q ∂freeMeasure D) ≤ P)
    (side : Bool) :
    (∫ q in cdfBand D j, signedSquareTail D y side q ∂freeMeasure D) ≤
      (1 + 4 * R / y) * P := by
  let w := y / 4
  have hw : 0 < w := by dsimp [w]; positivity
  let I := Finset.range (⌊R / w⌋₊ + 1)
  let J := fun i : ℕ => Icc ((i:ℝ) * w) (((i:ℝ)+1) * w)
  let s := fun i => expectedSelfOverlap D ⁻¹' J i
  have hmeas (i : ℕ) : MeasurableSet (s i) := (mean_measurable D) measurableSet_Icc
  let ν := (freeMeasure D).restrict (cdfBand D j)
  have hcov : ∀ᵐ q ∂ν, ∃ i ∈ I, q ∈ s i := by
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) (band_measurable D j),
      ae_restrict_of_ae (s := cdfBand D j) (Measure.support_mem_ae (μ := freeMeasure D))]
      with q hq hs
    have hx := hm q hq hs
    let x := expectedSelfOverlap D q
    let i := ⌊x / w⌋₊
    refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_le_floor (div_le_div_of_nonneg_right hx.2 hw.le))), ?_⟩
    exact ⟨(le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hx.1 hw.le)),
      (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)|>.le⟩
  calc
    _ ≤ ∑ i ∈ I, ∫ q in s i, signedSquareTail D y side q ∂ν :=
      integral_cover ((signed_integrable D y side).mono_measure Measure.restrict_le_self)
        (signed_nonneg D y side) I s (fun i _ => hmeas i) hcov
    _ ≤ ∑ _i ∈ I, P := by
      apply Finset.sum_le_sum
      intro i _
      rw [Measure.restrict_restrict (hmeas i), inter_comm]
      apply hb (J i) measurableSet_Icc ordConnected_Icc
      intro x hx z hz
      exact abs_le.mpr ⟨by change -w ≤ x - z; linarith [hx.1, hz.2],
        by change x - z ≤ w; linarith [hx.2, hz.1]⟩
    _ ≤ (1+4*R/y) * P := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hP
      dsimp [I]
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
      have hh := Nat.floor_le (div_nonneg hR hw.le)
      dsimp [w] at hh
      convert add_le_add_left hh (1:ℝ) using 1; ring

private theorem unsigned_square_tail (D : Trial) (q : Level) (y : ℝ) (hy : 0 ≤ y) :
    (∫ z in {z | y < |centeredSelf D q z|}, |centeredSelf D q z|^2 ∂physicalLaw D) =
      signedSquareTail D y true q + signedSquareTail D y false q := by
  let f := centeredSelf D q
  have hf : Measurable f :=
    (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).sub measurable_const
  let A := {z | y < f z}
  let B := {z | y < -f z}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  have hB : MeasurableSet B := measurableSet_lt measurable_const hf.neg
  have he : {z | y < |f z|} = A ∪ B := by
    ext z
    simp only [mem_ofPred_eq, mem_union, A, B, lt_abs]
  have hd : Disjoint A B := disjoint_left.mpr fun z (ha : y < f z) (hb : y < -f z) => by
    linarith
  have hi : Integrable (fun z => (f z)^2) (physicalLaw D) :=
    integrable_bounded (c := 1) (hf.pow_const 2) (ae_of_all _ fun z =>
      ⟨sq_nonneg _, by
        rw [← sq_abs]
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (self_abs_le D q z) 2⟩)
  change (∫ z in {z | y < |f z|}, |f z|^2 ∂physicalLaw D) = _
  simp only [sq_abs, he, setIntegral_union hd hB hi.integrableOn hi.integrableOn]
  simp only [signedSquareTail, ite_true, one_mul, Bool.false_eq_true,
    ite_false, neg_mul, A, B, f]

private def selfAbs (D : Trial) (p : Level × Sample D) := |centeredSelf D p.1 p.2|

private theorem self_abs_measurable (D : Trial) : Measurable (selfAbs D) :=
  (centered_measurable D).abs

private theorem self_moment_integrable (D : Trial) :
    Integrable (fun q => momentPower D q .self 3) (freeMeasure D) := by
  have hm : Measurable (fun q => momentPower D q .self 3) :=
    ((self_abs_measurable D).pow_const 3).stronglyMeasurable.integral_prod_right.measurable
  exact integrable_bounded hm (c := 8)
    (ae_of_all _ fun q => ⟨moment_nonneg D q .self, moment_le_eight D q .self⟩)

private theorem log_cutoff (D : Trial) {b : ℝ} (hb : 0 < b) (hb₂ : b ≤ 2) :
    Real.log (b / (D.N:ℝ)⁻¹) ≤ 2 * logSize D.N := by
  have hn : 0 < (D.N:ℝ) := by exact_mod_cast D.positiveSize
  rw [div_inv_eq_mul, Real.log_mul hb.ne' hn.ne']
  have h₁ := Real.log_le_log hb (show b ≤ 2 + (D.N:ℝ) by linarith [hb₂])
  have h₂ := Real.log_le_log hn (show (D.N:ℝ) ≤ 2 + (D.N:ℝ) by linarith)
  unfold logSize
  linarith

private theorem self_band_cube (D : Trial) (j : ℕ) {P R A : ℝ}
    (hP : 0 ≤ P) (hR : 0 ≤ R) (haA : (D.N:ℝ)⁻¹ ≤ A) (hvA : bandValue D.s j ≤ A)
    (hmean : ∀ q ∈ cdfBand D j, q ∈ freeSupport D → expectedSelfOverlap D q ∈ Icc 0 R)
    (hbin : ∀ y : ℝ, 0 < y → y ≤ 2 →
      ∀ J : Set ℝ, MeasurableSet J → J.OrdConnected →
        (∀ x ∈ J, ∀ z ∈ J, |x - z| ≤ y / 4) → ∀ side : Bool,
          (∫ q in cdfBand D j ∩ expectedSelfOverlap D ⁻¹' J,
            signedSquareTail D y side q ∂freeMeasure D) ≤ P / bandValue D.s j)
    (hhigh : ∀ q ∈ cdfBand D j, q ∈ freeSupport D → ∀ y : ℝ, A ≤ y → y ≤ 2 →
      momentTail D q .self y ≤ P / y^4) :
    (∫ q in cdfBand D j, momentPower D q .self 3 ∂freeMeasure D) ≤
      (D.N:ℝ)⁻¹ + 6 * (P / bandValue D.s j) * (A + 8 * R * logSize D.N) + 6 * P := by
  let a := (D.N:ℝ)⁻¹
  let b := min A 2
  let v := bandValue D.s j
  let ν := (freeMeasure D).restrict (cdfBand D j)
  let μ := ν.prod (physicalLaw D)
  let X := selfAbs D
  have hX : Measurable X := self_abs_measurable D
  have hXb (p) : 0 ≤ X p ∧ X p ≤ 2 :=
    ⟨abs_nonneg _, (self_abs_le D p.1 p.2).trans (by norm_num)⟩
  have hv : 0 < v := band_pos D j
  have ha : 0 < a := inv_pos.mpr (by exact_mod_cast D.positiveSize)
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast D.positiveSize)
  have hab : a ≤ b := le_min haA (ha₁.trans (by norm_num))
  have hb₂ : b ≤ 2 := min_le_right _ _
  have hA : 0 < A := ha.trans_le haA
  have hν : ν.real univ ≤ 2 * v := by
    rw [measureReal_restrict_apply_univ]
    exact band_mass_le D j
  have hμ : μ.real univ ≤ 1 := by
    have h : μ.real univ = ν.real univ := by
      rw [show (univ : Set (Level × Sample D)) = univ ×ˢ univ from univ_prod_univ.symm]
      simp only [μ, Measure.real, Measure.prod_prod, measure_univ, mul_one]
    rw [h, measureReal_restrict_apply_univ]
    exact (measureReal_mono (subset_univ _)).trans (free_mass_univ_le D)
  have hsmall : (∫ y in 0..a, cubeDensity μ X y) ≤ a := calc
    _ ≤ ∫ y in 0..a, 3*y^2 := by
      apply intervalIntegral.integral_mono_on ha.le (cubeDensity_integrable μ X le_rfl ha.le)
        ((by fun_prop : Continuous (fun y : ℝ => 3*y^2)).intervalIntegrable _ _)
      intro y _
      exact mul_le_of_le_one_right (by positivity) ((measureReal_mono (subset_univ _)).trans hμ)
    _ ≤ a := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (pow_le_one₀ ha.le ha₁ (n := 2)))]
  have hmid : (∫ y in a..b, cubeDensity μ X y) ≤
      6 * (P / v) * (A + 8 * R * logSize D.N) := by
    have hcont : ContinuousOn (fun y : ℝ => y⁻¹) (Icc a b) :=
      continuousOn_id.inv₀ fun y hy => (ha.trans_le hy.1).ne'
    have hcont' : ContinuousOn (fun y : ℝ => 1 + 4*R*y⁻¹) (Icc a b) :=
      continuousOn_const.add (continuousOn_const.mul hcont)
    calc
      _ ≤ ∫ y in a..b, 6 * (P / v) * (1 + 4*R*y⁻¹) := by
        apply intervalIntegral.integral_mono_on hab (cubeDensity_integrable μ X ha.le hab)
          ((continuousOn_const.mul hcont').intervalIntegrable_of_Icc hab)
        intro y hy
        have hy₀ := ha.trans_le hy.1
        have hS : MeasurableSet {p | y < X p} := measurableSet_lt measurable_const hX
        have hs := measure_tail_le_square μ hX hXb hy₀.le
        rw [tail_prod_integral ν (physicalLaw D) hS (hX.pow_const 2) (c := 1) zero_le_one
          (fun p => ⟨sq_nonneg _, by
            change |centeredSelf D p.1 p.2|^2 ≤ 1
            simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (self_abs_le D p.1 p.2) 2⟩)] at hs
        change _ ≤ ∫ q, ∫ z in {z | y < |centeredSelf D q z|},
          |centeredSelf D q z|^2 ∂physicalLaw D ∂ν at hs
        simp_rw [unsigned_square_tail D _ y hy₀.le] at hs
        rw [integral_add ((signed_integrable D y true).mono_measure Measure.restrict_le_self)
          ((signed_integrable D y false).mono_measure Measure.restrict_le_self)] at hs
        have hl (side : Bool) := signed_bin_sum D j hy₀ hR (div_nonneg hP hv.le)
          hmean (hbin y hy₀ (hy.2.trans hb₂)) side
        have ht := add_le_add (hl true) (hl false)
        unfold cubeDensity
        rw [mul_assoc]
        calc
          _ ≤ 3 * ((1 + 4 * R / y) * (P / v) + (1 + 4 * R / y) * (P / v)) :=
            mul_le_mul_of_nonneg_left (hs.trans ht) (by norm_num)
          _ = _ := by
            change _ = 6 * (P/v) * (1 + 4*R*y⁻¹)
            ring
      _ = 6 * (P / v) * (b - a + 4*R*Real.log (b/a)) := by
        have hi : IntervalIntegrable (fun y : ℝ => 4*R*y⁻¹) volume a b :=
          (continuousOn_const.mul hcont).intervalIntegrable_of_Icc hab
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (f := fun _ : ℝ => (1:ℝ)) intervalIntegrable_const hi,
          intervalIntegral.integral_const_mul (4*R), integral_inv_of_pos ha (ha.trans_le hab)]
        simp [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := by
        have hl := log_cutoff D (ha.trans_le hab) hb₂
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*R by positivity)
        have hbA : b ≤ A := min_le_left _ _
        linarith
  have hlarge : (∫ y in b..2, cubeDensity μ X y) ≤ 6 * P := by
    have hs (y : ℝ) (hy : A ≤ y) (hy₂ : y ≤ 2) :
        μ.real {p | y < X p} ≤ (2*v*P) / y^4 := by
      have hS : MeasurableSet {p | y < X p} := measurableSet_lt measurable_const hX
      calc
        _ = ∫ p in {p | y < X p}, (1:ℝ) ∂μ := by simp
        _ = ∫ q, momentTail D q .self y ∂ν := by
          rw [tail_prod_integral ν (physicalLaw D) hS measurable_const zero_le_one
            (fun _ => ⟨zero_le_one, le_rfl⟩)]
          simp [momentTail, X, selfAbs]
        _ ≤ ∫ _ : Level, P / y^4 ∂ν := by
          apply integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg) (integrable_const _)
          filter_upwards [ae_restrict_mem (μ := freeMeasure D) (band_measurable D j),
            ae_restrict_of_ae (s := cdfBand D j) (Measure.support_mem_ae (μ := freeMeasure D))]
            with q hq hs
          exact hhigh q hq hs y hy hy₂
        _ ≤ (2*v*P) / y^4 := by
          rw [integral_const, smul_eq_mul, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right hν (by positivity)
    calc
      _ ≤ 3 * (2*v*P) / A := cube_high μ X hA (by positivity) hs
      _ ≤ 6 * P := by
        apply (div_le_iff₀ hA).mpr
        calc
          _ = (6*P)*v := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hvA (by positivity)
  have hprod : Integrable (fun p => X p^3) μ :=
    integrable_bounded (c := 8) (hX.pow_const 3) (ae_of_all _ fun p =>
      ⟨pow_nonneg (hXb p).1 _, by
        simpa only [show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_left₀ (hXb p).1 (hXb p).2 3⟩)
  have hF : (∫ q in cdfBand D j, momentPower D q .self 3 ∂freeMeasure D) =
      ∫ p, X p^3 ∂μ :=
    (integral_prod _ hprod).symm
  rw [hF, cube_layer_cake μ hX (fun p => (hXb p).2) (fun p => (hXb p).1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cubeDensity_integrable μ X le_rfl ha.le) (cubeDensity_integrable μ X ha.le (hab.trans hb₂)),
    ← intervalIntegral.integral_add_adjacent_intervals (cubeDensity_integrable μ X ha.le hab)
      (cubeDensity_integrable μ X (ha.le.trans hab) hb₂)]
  linarith only [hsmall, hmid, hlarge]

private theorem thermal_cube_bound (D : Trial) (q : Level) {A P V : ℝ}
    (hA : 0 < A) (hP : 0 ≤ P) (hV : 0 ≤ V)
    (htrace : physicalThermalSquare D q ≤ V)
    (hhigh : ∀ y : ℝ, A ≤ y → y ≤ 2 → momentTail D q .thermal y ≤ P / y^4) :
    momentPower D q .thermal 3 ≤ 3 * A * V + 3 * P / A := by
  let μ := replicaLaw D q
  let X := thermalAbs D q
  let b := min A 2
  have hb : 0 ≤ b := le_min hA.le (by norm_num)
  have hb₂ : b ≤ 2 := min_le_right _ _
  have hX : Measurable X := thermal_measurable D q
  have hXb (z) : 0 ≤ X z ∧ X z ≤ 2 := ⟨abs_nonneg _, thermal_le_two D q z⟩
  have hi : Integrable (fun z => X z^2) μ := integrable_bounded (c := 4) (hX.pow_const 2)
    (ae_of_all _ fun z => ⟨sq_nonneg _, by
      simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (hXb z).1 (hXb z).2 2⟩)
  have hlo : (∫ y in 0..b, cubeDensity μ X y) ≤ 3 * A * V := calc
    _ ≤ ∫ _y in 0..b, 3 * V := by
      apply intervalIntegral.integral_mono_on hb (cubeDensity_integrable μ X le_rfl hb)
        intervalIntegrable_const
      intro y hy
      have hs := measure_tail_le_square μ hX hXb hy.1
      have ht : (∫ z in {z | y < X z}, X z^2 ∂μ) ≤ physicalThermalSquare D q := by
        unfold physicalThermalSquare
        simp only [← sq_abs (overlap D.N _ _ - selfOverlap D q _)]
        exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _) hi
      unfold cubeDensity
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs.trans (ht.trans htrace)) (by norm_num)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      calc
        b * (3*V) ≤ A * (3*V) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = _ := by ring
  change (∫ z, X z^3 ∂μ) ≤ _
  rw [cube_layer_cake μ hX (fun z => (hXb z).2) (fun z => (hXb z).1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (cubeDensity_integrable μ X le_rfl hb) (cubeDensity_integrable μ X hb hb₂)]
  exact add_le_add hlo (cube_high μ X hA hP hhigh)

private theorem band_cube (D : Trial) (j : ℕ) {K U Δ P : ℝ}
    (hK : 0 ≤ K) (hU : 1 ≤ U) (hΔ : (D.N:ℝ)⁻¹ ≤ Δ) (haP : (D.N:ℝ)⁻¹ ≤ P)
    (hmean : ∀ q ∈ cdfBand D j, q ∈ freeSupport D →
      expectedSelfOverlap D q ∈ Icc 0 (8*K*(bandValue D.s j+Δ)))
    (hbin : ∀ y : ℝ, 0 < y → y ≤ 2 →
      ∀ J : Set ℝ, MeasurableSet J → J.OrdConnected →
        (∀ x ∈ J, ∀ z ∈ J, |x - z| ≤ y / 4) → ∀ side : Bool,
          (∫ q in cdfBand D j ∩ expectedSelfOverlap D ⁻¹' J,
            signedSquareTail D y side q ∂freeMeasure D) ≤ P / bandValue D.s j)
    (htrace : ∀ q ∈ cdfBand D j, q ∈ freeSupport D →
      physicalThermalSquare D q ≤ P / bandValue D.s j ^ 2)
    (hhigh : ∀ q ∈ cdfBand D j, q ∈ freeSupport D → ∀ (test : MomentTest) (y : ℝ),
      U*(bandValue D.s j+Δ) ≤ y → y ≤ 2 → momentTail D q test y ≤ P / y^4)
    (test : MomentTest) {s : Set Level} (hs : MeasurableSet s) (hsub : s ⊆ cdfBand D j) :
    (∫ q in s, momentPower D q test 3 ∂freeMeasure D) ≤
      4*(12*U+384*K+13) * logSize D.N * P * (1 + Δ / bandValue D.s j) := by
  let v := bandValue D.s j
  let A := U*(v+Δ)
  let R := 8*K*(v+Δ)
  let L := logSize D.N
  let W := 1 + Δ/v
  let Q := L*P*W
  let T := 3*A*(P/v^2) + 3*P/A
  have hv : 0 < v := band_pos D j
  have ha : 0 < (D.N:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast D.positiveSize)
  have hΔ₀ : 0 ≤ Δ := ha.le.trans hΔ
  have hP : 0 ≤ P := ha.le.trans haP
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA' : v+Δ ≤ A := le_mul_of_one_le_left (by positivity) hU
  have hvA : v ≤ A := (le_add_of_nonneg_right hΔ₀).trans hA'
  have haA : (D.N:ℝ)⁻¹ ≤ A := hΔ.trans ((le_add_of_nonneg_left hv.le).trans hA')
  have hA : 0 < A := hv.trans_le hvA
  have hL : 1 ≤ L := logSize_ge_one _
  have hW : 1 ≤ W := le_add_of_nonneg_right (div_nonneg hΔ₀ hv.le)
  have hPW : P ≤ P*W := le_mul_of_one_le_right hP hW
  have hQ' : P*W ≤ Q := by
    change P*W ≤ L*P*W
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hL
  have hQ : P ≤ Q := hPW.trans hQ'
  have he : v * W = v+Δ := by dsimp [W]; field_simp [hv.ne']
  have hself : (∫ q in cdfBand D j, momentPower D q .self 3 ∂freeMeasure D) ≤
      (6*(U+64*K)+7)*Q := by
    refine (self_band_cube D j hP hR haA hvA hmean hbin
      (fun q hq hq' => hhigh q hq hq' .self)).trans ?_
    change (D.N:ℝ)⁻¹ + 6*(P/v)*(A+8*R*L) + 6*P ≤ _
    have hmid : 6*(P/v)*(A+8*R*L) ≤ 6*(U+64*K)*Q := calc
      _ = (6*P*W)*(U+64*K*L) := by dsimp [A, R]; rw [← he]; field_simp [hv.ne']; ring
      _ ≤ (6*P*W)*((U+64*K)*L) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [mul_nonneg hU₀ (sub_nonneg.mpr hL)]
      _ = _ := by dsimp [Q]; ring
    linarith only [haP.trans hQ, hmid, hQ, show (6*(U+64*K)+7)*Q = 6*(U+64*K)*Q + 7*Q by ring]
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hprice : 2*v*T ≤ (6*U+6)*Q := by
    have hsecond : 2*v*(3*P/A) ≤ 6*P := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hA).mpr
      calc
        _ = (6*P)*v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hvA (by positivity)
    calc
      _ = (6*U)*(P*W) + 2*v*(3*P/A) := by
        dsimp [T, A]
        rw [← he]
        field_simp [hv.ne', hA.ne']; ring
      _ ≤ (6*U)*Q + 6*Q := by
        exact add_le_add (mul_le_mul_of_nonneg_left hQ' (by positivity))
          (hsecond.trans (mul_le_mul_of_nonneg_left hQ (by norm_num)))
      _ = _ := by ring
  let g := fun q => 4*(T + momentPower D q .self 3)
  have hg : Integrable g (freeMeasure D) :=
    ((integrable_const T).add (self_moment_integrable D)).const_mul 4
  have hgn : ∀ q, 0 ≤ g q := fun q =>
    mul_nonneg (by norm_num) (add_nonneg hT (moment_nonneg D q .self))
  calc
    _ ≤ ∫ q in s, g q ∂freeMeasure D := by
      apply integral_mono_of_nonneg (ae_of_all _ fun q => moment_nonneg D q test) hg.integrableOn
      filter_upwards [ae_restrict_mem (μ := freeMeasure D) hs,
        ae_restrict_of_ae (s := s) (Measure.support_mem_ae (μ := freeMeasure D))] with q hq hq'
      have ht := thermal_cube_bound D q hA hP (div_nonneg hP (sq_nonneg _))
        (htrace q (hsub hq) hq') (hhigh q (hsub hq) hq' .thermal)
      have hp := moment_nonneg D q .self
      change momentPower D q .thermal 3 ≤ T at ht
      change momentPower D q test 3 ≤ 4*(T + momentPower D q .self 3)
      cases test with
      | self => linarith
      | thermal => linarith
      | overlap => exact (overlap_cube_le D q).trans (by linarith)
    _ ≤ ∫ q in cdfBand D j, g q ∂freeMeasure D :=
      integral_mono_measure (Measure.restrict_mono hsub le_rfl) (ae_of_all _ hgn) hg.integrableOn
    _ = 4*((freeMeasure D).real (cdfBand D j)*T +
        ∫ q in cdfBand D j, momentPower D q .self 3 ∂freeMeasure D) := by
      dsimp only [g]
      rw [integral_const_mul, integral_add (integrable_const _) (self_moment_integrable D).integrableOn,
        setIntegral_const, smul_eq_mul]
    _ ≤ 4*((6*U+6)*Q + (6*(U+64*K)+7)*Q) :=
      mul_le_mul_of_nonneg_left (add_le_add
        ((mul_le_mul_of_nonneg_right (band_mass_le D j) hT).trans hprice) hself) (by norm_num)
    _ = _ := by dsimp [Q, L, W, v]; ring

private theorem upper_cube (D : Trial) (test : MomentTest) {P Δ B v : ℝ}
    (hB : 0 ≤ B) (hΔ : 0 ≤ Δ) (hv : 0 < v) (haP : (D.N:ℝ)⁻¹ ≤ P)
    (hband : ∀ j (s : Set Level), MeasurableSet s → s ⊆ cdfBand D j →
      (∫ q in s, momentPower D q test 3 ∂freeMeasure D) ≤
        B * logSize D.N * P * (1 + Δ / bandValue D.s j)) :
    (∫ q in {q : Level | v ≤ cdf D q}, momentPower D q test 3 ∂freeMeasure D) ≤
      (16+4*B) * logSize D.N^2 * P * (1+Δ/v) := by
  classical
  let a := (D.N:ℝ)⁻¹
  let L := logSize D.N
  let W := 1+Δ/v
  let f := fun q => momentPower D q test 3
  let E := {q : Level | v ≤ cdf D q}
  let F := {q : Level | cdf D q ≤ 2*a}
  let S := E ∩ F
  let T := E \ F
  have hE : MeasurableSet E := measurableSet_le measurable_const (cdf_measurable D)
  have hF : MeasurableSet F := measurableSet_le (cdf_measurable D) measurable_const
  have hT : MeasurableSet T := hE.diff hF
  have ha : 0 < a := inv_pos.mpr (by exact_mod_cast D.positiveSize)
  have hP : 0 ≤ P := ha.le.trans haP
  have hL : 1 ≤ L := logSize_ge_one _
  have hW : 1 ≤ W := le_add_of_nonneg_right (div_nonneg hΔ hv.le)
  change (∫ q in E, f q ∂freeMeasure D) ≤ _
  by_cases hi : IntegrableOn f E (freeMeasure D)
  swap
  · rw [integral_undef hi]
    positivity
  have h₁ : (∫ q in S, f q ∂freeMeasure D) ≤ 16 * P := calc
    _ ≤ ∫ _q : Level in S, (8:ℝ) ∂freeMeasure D :=
      integral_mono_of_nonneg (ae_of_all _ fun q => moment_nonneg D q test) (integrable_const _)
        (ae_of_all _ fun q => moment_le_eight D q test)
    _ = (freeMeasure D).real S * 8 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (2*a)*8 := mul_le_mul_of_nonneg_right
      ((measureReal_mono inter_subset_right).trans (free_mass_le D (by positivity))) (by norm_num)
    _ ≤ _ := by linarith
  obtain ⟨I, hI, hidx⟩ := large_bands D
  let J := I.filter (fun j => v ≤ 2 * bandValue D.s j)
  have h₂ : (∫ q in T, f q ∂freeMeasure D) ≤ 4*B*L^2*P*W := by
    have hcov : ∀ᵐ q ∂(freeMeasure D).restrict T, ∃ j ∈ J, q ∈ cdfBand D j := by
      filter_upwards [ae_restrict_mem (μ := freeMeasure D) hT] with q hq
      obtain ⟨j, hj⟩ := exists_band D q
      have hb := mem_band.mp hj
      have hh : 2*a < cdf D q := lt_of_not_ge hq.2
      exact ⟨j, Finset.mem_filter.mpr ⟨hidx j (by linarith [hb.2])
        (hb.1.trans (cdf_upper D q)), hq.1.trans hb.2.le⟩, hj⟩
    calc
      _ ≤ ∑ j ∈ J, ∫ q in cdfBand D j, f q ∂(freeMeasure D).restrict T :=
        integral_cover (hi.mono_set sdiff_subset) (fun q => moment_nonneg D q test) J
          (cdfBand D) (fun j _ => band_measurable D j) hcov
      _ ≤ ∑ _j ∈ J, (B*L*P)*(2*W) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Measure.restrict_restrict (band_measurable D j)]
        apply (hband j _ ((band_measurable D j).inter hT) inter_subset_left).trans
        have hh := (Finset.mem_filter.mp hj).2
        have hhalf : v/2 ≤ bandValue D.s j := by linarith
        have hd := div_le_div_of_nonneg_left hΔ (show 0 < v/2 by positivity) hhalf
        have hde : Δ / (v/2) = 2*(Δ/v) := by ring
        rw [hde] at hd
        exact mul_le_mul_of_nonneg_left (by dsimp only [W]; linarith) (by positivity)
      _ ≤ (2*L)*((B*L*P)*(2*W)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (by exact_mod_cast Finset.card_filter_le I (fun j => v ≤ 2 * bandValue D.s j) :
          (J.card:ℝ) ≤ (I.card:ℝ)).trans hI
      _ = _ := by ring
  have hd : Disjoint S T := disjoint_left.mpr fun q hq hq' => hq'.2 hq.2
  have hu : S ∪ T = E := by
    ext q
    simp only [S, T, mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hL₂ : 1 ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
  have hh : P ≤ L^2*P*W :=
    (le_mul_of_one_le_left hP hL₂).trans (le_mul_of_one_le_right (by positivity) hW)
  rw [← hu, setIntegral_union hd hT (hi.mono_set inter_subset_left) (hi.mono_set sdiff_subset)]
  calc
    _ ≤ 16*(L^2*P*W) + 4*B*L^2*P*W :=
      add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hh (by norm_num))) h₂
    _ = _ := by dsimp [W, L]; ring

public theorem integratedCube_of_deps :
    SKUpper.BandThermalTraceStatement → SKUpper.MeanBinTailsStatement →
    SKUpper.HighTailStatement → SKUpper.SupportTraceStatement →
    SKUpper.IntegratedCubeOfDepsStatement := by
  intro thermal bins high support _ _ _ _ β K hβ hK
  obtain ⟨Cₜ, hCₜ, hthermal⟩ := thermal.2 β hβ
  obtain ⟨Cᵦ, hCᵦ, hbins⟩ := bins β hβ
  obtain ⟨C₀, Cₕ, hC₀, hCₕ, hhigh⟩ := high β K hβ hK
  let U := max 1 C₀
  let c := max 1 (max Cₜ Cᵦ)
  let p := Cₜ+Cᵦ+Cₕ+β^2+1
  let B := 4*(12*U+384*K+13)
  let F := 16+4*B
  let C := max (c+2) (F*p)
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hc : 1 ≤ c := le_max_left _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hC : 0 < C := (show 0 < c+2 by linarith).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro D hD Δ hcmp test
  let L := logSize D.N
  let M := clockMass D.N D.β D.ρ
  let P := p * L^c / M
  have hL : 1 ≤ L := logSize_ge_one _
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have ha : 0 < (D.N:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast D.positiveSize)
  have hΔ : 0 ≤ Δ := ha.le.trans hcmp.2.1
  have hM : 0 < M := by
    have hρ := hcmp.1.2.2.1
    have hN : 0 < (D.N:ℝ) := by exact_mod_cast D.positiveSize
    change 0 < (D.N:ℝ) * (D.β^2 * D.ρ)
    rw [hD]
    positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hcL : 1 ≤ L^c := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hL (zero_le_one.trans hc)
  have hpL : p ≤ p * L^c := le_mul_of_one_le_right hp.le hcL
  have hcut : (D.N:ℝ)⁻¹ ≤ P := by
    have hN : 0 < (D.N:ℝ) := by exact_mod_cast D.positiveSize
    change _ ≤ p * L^c / M
    apply (le_div_iff₀ hM).mpr
    calc
      _ = β^2 * D.ρ := by
        dsimp [M, clockMass, fieldSpeed]
        rw [hD]
        field_simp
      _ ≤ β^2 := mul_le_of_le_one_right (sq_nonneg _) D.timeRange.2
      _ ≤ p := by dsimp [p]; linarith
      _ ≤ _ := hpL
  have hprice {k : ℝ} (hk : k ≤ p) (hle : k ≤ c) : k * L^k / M ≤ P :=
    div_le_div_of_nonneg_right
      (mul_le_mul hk (Real.rpow_le_rpow_of_exponent_le hL hle) (by positivity) hp.le) hM.le
  have hpₜ : Cₜ * L^Cₜ / M ≤ P :=
    hprice (by dsimp [p]; linarith [sq_nonneg β]) ((le_max_left _ _).trans (le_max_right _ _))
  have hpᵦ : Cᵦ * L^Cᵦ / M ≤ P :=
    hprice (by dsimp [p]; linarith [sq_nonneg β]) ((le_max_right _ _).trans (le_max_right _ _))
  have hpₕ : Cₕ / M ≤ P := div_le_div_of_nonneg_right
    ((show Cₕ ≤ p by dsimp [p]; linarith [sq_nonneg β]).trans hpL) hM.le
  have hband (j : ℕ) (s : Set Level) (hs : MeasurableSet s) (hsub : s ⊆ cdfBand D j) :
      (∫ q in s, momentPower D q test 3 ∂freeMeasure D) ≤
        B * L * P * (1 + Δ / bandValue D.s j) := by
    let v := bandValue D.s j
    have hv : 0 < v := band_pos D j
    apply band_cube D j hK₀ hU hcmp.2.1 hcut _ _ _ _ test hs hsub
    · intro q hq hq'
      have h := support D hcmp.1 q hq'
      have hqΔ := (hcmp.2.2 q).2
      have hcdf : cdf D q < 2*v := (mem_band.mp hq).2
      refine ⟨h.2.1, ?_⟩
      calc
        _ ≤ 4 * (q:ℝ) := h.2.2.1
        _ ≤ 4 * (K * (cdf D q + Δ)) := mul_le_mul_of_nonneg_left hqΔ (by norm_num)
        _ ≤ 8 * K * (v+Δ) := by
          have hv' : cdf D q + Δ ≤ 2 * (v+Δ) := by linarith
          linarith only [mul_le_mul_of_nonneg_left hv' hK₀,
            show 4 * (K * (2*(v+Δ))) = 8*K*(v+Δ) by ring]
    · intro y hy hy₂ J hJ hJo hdiam side
      have h := hbins D hD hcmp.1 j y hy hy₂ J hJ hJo hdiam side
      calc
        _ ≤ Cᵦ * L^Cᵦ / (M * v) := h
        _ = (Cᵦ * L^Cᵦ / M) / v := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hpᵦ hv.le
    · intro q hq hq'
      have h := (hthermal D hD hcmp.1).1 q hq'
      have hlong : 0 ≤ longitudinal D q := integral_nonneg fun _ => sq_nonneg _
      have hcdf : v ≤ cdf D q := (mem_band.mp hq).1
      calc
        _ ≤ longitudinal D q + physicalThermalSquare D q := le_add_of_nonneg_left hlong
        _ ≤ Cₜ * L^Cₜ / (M * cdf D q ^ 2) := h
        _ = (Cₜ * L^Cₜ / M) / cdf D q ^ 2 := by ring
        _ ≤ P / cdf D q ^ 2 := div_le_div_of_nonneg_right hpₜ (sq_nonneg _)
        _ ≤ _ := div_le_div_of_nonneg_left hP (by positivity) (pow_le_pow_left₀ hv.le hcdf 2)
    · intro q hq hq' t y hy hy₂
      have hpos : 0 < U*(v+Δ) := by positivity
      have hth : C₀*(v+Δ) ≤ y :=
        (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) C₀) (by positivity)).trans hy
      have ht := hhigh D hD Δ hcmp j q hq hq' t y (hpos.trans_le hy) hth hy₂
      calc
        _ ≤ Cₕ / (M * y^4) := ht
        _ = (Cₕ / M) / y^4 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hpₕ (by positivity)
  have hconst (W : ℝ) (hW : 0 ≤ W) : F * L^2 * P * W ≤ C * L^C * W / M := calc
    _ = (F*p) * L^(c+2) * W / M := by
      dsimp only [P]
      rw [Real.rpow_add hL₀, Real.rpow_two]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hM.le
      apply mul_le_mul_of_nonneg_right _ hW
      exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _))
        (by positivity) hC.le
  refine ⟨?_, ?_⟩
  · intro j
    have hW : 0 ≤ 1 + Δ / bandValue D.s j := by
      have := band_pos D j
      positivity
    calc
      _ ≤ B * L * P * (1 + Δ / bandValue D.s j) :=
        hband j _ (band_measurable D j) Subset.rfl
      _ ≤ F * L^2 * P * (1 + Δ / bandValue D.s j) := by
        have hBF : B ≤ F := by dsimp [F]; linarith
        have hL₂ : L ≤ L^2 := by nlinarith [mul_nonneg hL₀.le (sub_nonneg.mpr hL)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul hBF hL₂ hL₀.le hF) hP) hW
      _ ≤ _ := hconst _ hW
  · intro v hv
    exact (upper_cube D test hB hΔ hv hcut hband).trans (hconst _ (by positivity))

end SKUpper
