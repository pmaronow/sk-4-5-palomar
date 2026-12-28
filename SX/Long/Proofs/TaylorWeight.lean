module
public import SX.Long.Statements.TaylorCubic
public import UCoarseBand

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set
open SKUpper
open SKSharp.Long SKSharp.Long.Taylor

private theorem freeFinite (D : Trial) : IsFiniteMeasure (freeMeasure D) := by
  unfold freeMeasure
  infer_instance

private theorem integrable_of_bdd {μ : Measure Level} [IsFiniteMeasure μ] {f : Level → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

private theorem rpow23_le (X A : ℝ) (hX : 0 ≤ X) (hA : 0 < A) :
    X ^ (2 / 3 : ℝ) ≤ A ^ 2 + X / A := by
  have hz0 : 0 ≤ X ^ (1 / 3 : ℝ) := Real.rpow_nonneg hX _
  have hz3 : (X ^ (1 / 3 : ℝ)) ^ 3 = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
    norm_num
  have h23 : X ^ (2 / 3 : ℝ) = (X ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
    norm_num
  rw [h23]
  generalize X ^ (1 / 3 : ℝ) = z at hz0 hz3 ⊢
  rw [← hz3]
  rcases le_total z A with h | h
  · have h1 : z ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hz0 h 2
    have h2 : 0 ≤ z ^ 3 / A := div_nonneg (pow_nonneg hz0 3) hA.le
    linarith
  · have h2 : z ^ 2 ≤ z ^ 3 / A := by
      rw [le_div_iff₀ hA]
      nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h)]
    have h3 : 0 ≤ A ^ 2 := sq_nonneg A
    linarith

private theorem vm_le_four (D : Trial) (hC : VarianceClockGeometry D) (q : Level) :
    ((varianceMap D q : Level) : ℝ) ≤ 4 * (q : ℝ) := by
  obtain ⟨-, -, -, -, -, h0, -, hsec, -⟩ := hC
  by_cases hq : q = 0
  · subst hq
    simp [h0]
  · have hle : (0 : Level) ≤ q := by
      show ((0 : Level) : ℝ) ≤ (q : ℝ)
      simp
      exact q.2.1
    have hlt : (0 : Level) < q := lt_of_le_of_ne hle (Ne.symm hq)
    have h := (hsec 0 q hlt).2
    rw [h0] at h
    simp at h
    linarith

private theorem cdf_meas (D : Trial) : Measurable (fun q : Level => cdf D q) :=
  (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe

private theorem vm_meas (D : Trial) (hC : VarianceClockGeometry D) :
    Measurable (fun q : Level => ((varianceMap D q : Level) : ℝ)) :=
  (continuous_subtype_val.comp (SKSharp.UpperFlank.varianceMap_continuous hC)).measurable

private theorem vm_bd (D : Trial) (q : Level) :
    0 ≤ ((varianceMap D q : Level) : ℝ) ∧ ((varianceMap D q : Level) : ℝ) ≤ 1 :=
  ⟨(varianceMap D q).2.1, (varianceMap D q).2.2⟩

private theorem gain_bd (d : Row) (q : Level) : 0 ≤ gain d q ∧ gain d q ≤ 2 := by
  have h1 : 0 ≤ cdf d.D (q : ℝ) := Paper.parisiCDF_nonneg _ _
  have h2 : cdf d.D (q : ℝ) ≤ 1 := Paper.parisiCDF_le_one _ _
  have h3 := vm_bd d.D q
  unfold gain
  constructor <;> linarith

private theorem m_bd {d : Row} {t : ℝ} (hm : Moments d t) (x : Level) :
    0 ≤ m d 3 x ∧ m d 3 x ≤ 8 := by
  obtain ⟨h1, h2⟩ := (hm.bound 3).2 x
  refine ⟨h1, ?_⟩
  norm_num at h2
  linarith

private theorem gain_band (d : Row) (v : ℝ) (hΔ : 0 ≤ d.Δ) (hR0 : 0 ≤ d.R) (q : Level)
    (hq1 : cdf d.D (q : ℝ) ≤ 2 * v) :
    gain d q ≤ (2 + 8 * d.R) * (v + d.Δ) := by
  have hc := (d.moment.2.2 q).2
  have hV := vm_le_four d.D d.geo.clock q
  have hqR : (q : ℝ) ≤ d.R * (2 * v + d.Δ) :=
    le_trans hc (mul_le_mul_of_nonneg_left (by linarith) hR0)
  unfold gain
  nlinarith [mul_nonneg hR0 hΔ]

private theorem band_meas (D : Trial) (i : ℕ) : MeasurableSet (cdfBand D i) :=
  (show (cdfBand D i).OrdConnected from ⟨Geometry.cdfBand_interval D i⟩).measurableSet

private theorem band_mass_le (D : Trial) (i : ℕ) :
    (freeMeasure D).real (cdfBand D i) ≤ 2 * bandValue D.s i := by
  let v := bandValue D.s i
  have hband : MeasurableSet (cdfBand D i) := band_meas D i
  have hq : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hset : (freeQuantile D ⁻¹' cdfBand D i) ∩ Ioo 0 (1 - D.s) ⊆ Ioc 0 (2 * v) := by
    intro w hw
    have hLower := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative D.profile.val D.s
      ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩ hw.2
    change D.s + w ≤ cdf D (freeQuantile D w) at hLower
    have hUpper : cdf D (freeQuantile D w) ≤ 2 * v := by
      rcases hw.1.2.2 with ht | ⟨ht, he⟩
      · exact ht.le
      · rw [he]; exact ht.le
    exact ⟨hw.2.1, by linarith [D.floorRange.1.le]⟩
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  rw [Measure.real, ← hmap, Measure.map_apply hq hband]
  change ((volume.restrict (Ioo 0 (1 - D.s))) (freeQuantile D ⁻¹' cdfBand D i)).toReal ≤ _
  rw [Measure.restrict_apply (hq hband)]
  change (volume ((freeQuantile D ⁻¹' cdfBand D i) ∩ Ioo 0 (1 - D.s))).toReal ≤ 2 * v
  calc
    _ ≤ (volume (Ioc (0 : ℝ) (2 * v))).toReal :=
      ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono hset)
    _ = 2 * v := by
      rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal]
      exact mul_nonneg (by norm_num) (Geometry.bandValue_pos D i).le

private theorem mem_cut (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (i : ℕ) :
    i ∈ cutBandIndices s ↔ bandValue s i ≤ 1 := by
  have hBase : (1 : ℝ) < 2 := by norm_num
  have hLog := Real.logb_nonneg hBase ((one_le_inv₀ hs).2 hs₁)
  rw [cutBandIndices, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hLog,
    Real.le_logb_iff_rpow_le hBase (inv_pos.mpr hs), Real.rpow_natCast, ← one_div]
  exact le_div_iff₀ hs

private theorem card_cut_le (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) :
    ((cutBandIndices s).card : ℝ) ≤ 1 + Real.logb 2 s⁻¹ := by
  have hLog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ((one_le_inv₀ hs).2 hs₁)
  rw [cutBandIndices, Finset.card_range, Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le hLog]

private theorem cover (D : Trial) (q : Level) :
    ∃ i ∈ cutBandIndices D.s, q ∈ cdfBand D i := by
  have hs := D.floorRange.1
  have hlo : D.s ≤ cdf D q :=
    QuantitativePaper.parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property q
  have hhi : cdf D q ≤ 1 := Paper.parisiCDF_le_one _ _
  have hs1 : 1 ≤ cdf D q / D.s := (one_le_div hs).mpr hlo
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hs1 (by norm_num : (1 : ℝ) < 2)
  have hiLo : bandValue D.s n ≤ cdf D q := by
    have h := (le_div_iff₀ hs).mp hn1
    change (2 : ℝ) ^ n * D.s ≤ cdf D q
    exact h
  have hiHi : cdf D q < 2 * bandValue D.s n := by
    have h := (div_lt_iff₀ hs).mp hn2
    change cdf D q < 2 * ((2 : ℝ) ^ n * D.s)
    rw [pow_succ] at h
    linarith
  have hv1 : bandValue D.s n ≤ 1 := hiLo.trans hhi
  refine ⟨n, (mem_cut D.s hs (D.floorRange.2.trans (by norm_num)) n).mpr hv1, ?_⟩
  exact ⟨hv1, hiLo, Or.inl hiHi⟩

private theorem rpow_const_bound (X Y p : ℝ) (hX : 0 ≤ X) (hXY : X ≤ Y) (hp : 0 ≤ p) :
    X ^ p ≤ Y ^ p := Real.rpow_le_rpow hX hXY hp

private theorem band_arith (v Δ A t R G B J2 J3 : ℝ) (hv1 : v ≤ 1) (ht : 1 ≤ t) (hR : 1 ≤ R)
    (hG0 : 0 ≤ G) (hΔG : Δ ≤ 1 + G) (hQ : Δ * (A - 1) ≤ G)
    (eA : (v + Δ) * A = v + 2 * Δ + Δ * (A - 1))
    (eB : 2 * v * A ^ 2 = 2 * v + 4 * Δ + 2 * (Δ * (A - 1)))
    (hB : B ≤ 2 * v) (hJ2 : J2 ≤ 2 * v * A ^ 2 + t)
    (hJ3 : J3 ≤ (2 + 8 * R) * (v + Δ) * (t * A)) :
    B + J2 + J3 ≤ (15 + 24 * R) * t * (1 + G) := by
  have hc0 : 0 ≤ (2 + 8 * R) * t := mul_nonneg (by linarith) (by linarith)
  have hJ3' : (2 + 8 * R) * (v + Δ) * (t * A) = (2 + 8 * R) * t * (v + 2 * Δ + Δ * (A - 1)) := by
    linear_combination ((2 + 8 * R) * t) * eA
  have hX : v + 2 * Δ + Δ * (A - 1) ≤ 3 * (1 + G) := by linarith
  have hY : (2 + 8 * R) * t * (v + 2 * Δ + Δ * (A - 1)) ≤ (2 + 8 * R) * t * (3 * (1 + G)) :=
    mul_le_mul_of_nonneg_left hX hc0
  have hT : t ≤ t * (1 + G) := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t) hG0]
  have hE : 1 + G ≤ t * (1 + G) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : (0 : ℝ) ≤ 1 + G)]
  have hZ : 4 * v + 4 * Δ + 2 * (Δ * (A - 1)) ≤ 8 * (1 + G) := by linarith
  have hpoly : (2 + 8 * R) * t * (3 * (1 + G)) = 6 * (t * (1 + G)) + 24 * R * (t * (1 + G)) := by
    ring
  have hpoly2 : (15 + 24 * R) * t * (1 + G) =
      8 * (t * (1 + G)) + t * (1 + G) + (6 * (t * (1 + G)) + 24 * R * (t * (1 + G))) := by
    ring
  have hsum : B + J2 + J3 ≤ 2 * v + (2 * v * A ^ 2 + t) + (2 + 8 * R) * (v + Δ) * (t * A) := by
    linarith
  rw [hJ3', eB] at hsum
  linarith [hsum, hY, hZ, hE, hT, hpoly, hpoly2]

private theorem band_price (d : Row) (t : ℝ) (hb : Base d) (hm : Moments d t) (ht : 1 ≤ t)
    (i : ℕ) (hlo : d.D.s ≤ bandValue d.D.s i) (hhi : bandValue d.D.s i ≤ 1) :
    ∫ x in cdfBand d.D i, weight d x ∂(freeMeasure d.D) ≤
      (15 + 24 * d.R) * t * (1 + d.Δ ^ 2 / d.D.s) := by
  have : IsFiniteMeasure (freeMeasure d.D) := freeFinite d.D
  obtain ⟨hM, -, -, -, -, hΔ⟩ := hb.signs
  have hs0 : 0 < d.D.s := d.D.floorRange.1
  have hs1 : d.D.s ≤ 1 := by linarith [d.D.floorRange.2]
  have hv0 : 0 < bandValue d.D.s i := Geometry.bandValue_pos d.D i
  have hR0 : 0 ≤ d.R := by linarith [d.hR]
  have hR1 : 1 ≤ d.R := d.hR
  have hmeas : Measurable (fun x => m d 3 x) := (hm.bound 3).1
  have hmb : ∀ x, 0 ≤ m d 3 x ∧ m d 3 x ≤ 8 := m_bd hm
  have hIm : Integrable (fun x => m d 3 x) (freeMeasure d.D) :=
    integrable_of_bdd hmeas (C := 8) (fun x => by
      rw [abs_of_nonneg (hmb x).1]; exact (hmb x).2)
  have hBm : MeasurableSet (cdfBand d.D i) := band_meas d.D i
  have hmass := band_mass_le d.D i
  have hcube := hm.cube i
  have hB : ∀ q ∈ cdfBand d.D i,
      bandValue d.D.s i ≤ cdf d.D (q : ℝ) ∧ cdf d.D (q : ℝ) ≤ 2 * bandValue d.D.s i := by
    intro q hq
    obtain ⟨-, h1, h2⟩ := hq
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | ⟨h2, h3⟩
    · linarith
    · linarith
  have hGain : ∀ q ∈ cdfBand d.D i,
      gain d q ≤ (2 + 8 * d.R) * (bandValue d.D.s i + d.Δ) := fun q hq =>
    gain_band d _ hΔ hR0 q (hB q hq).2

  generalize hv : bandValue d.D.s i = v at *
  generalize hA : 1 + d.Δ / v = A at hcube
  have hvA : 0 < A := by
    rw [← hA]
    have : 0 ≤ d.Δ / v := div_nonneg hΔ hv0.le
    linarith
  have hA1 : 1 ≤ A := by
    rw [← hA]
    have : 0 ≤ d.Δ / v := div_nonneg hΔ hv0.le
    linarith
  have hcube' : ∫ x in cdfBand d.D i, m d 3 x ∂(freeMeasure d.D) ≤ t * A / d.M := by
    simpa only [← hA] using hcube
  have hvA' : v * A = v + d.Δ := by
    rw [← hA]
    field_simp
  have hg : Measurable (fun x => gain d x) := (cdf_meas d.D).add (vm_meas d.D d.geo.clock)
  have hI1 : Integrable (fun x => (d.M * m d 3 x) ^ (2 / 3 : ℝ)) (freeMeasure d.D) := by
    refine integrable_of_bdd (C := (d.M * 8) ^ (2 / 3 : ℝ))
      ((measurable_const.mul hmeas).pow_const _) ?_
    intro x
    have h0 : 0 ≤ d.M * m d 3 x := mul_nonneg hM.le (hmb x).1
    rw [abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_rpow h0 (mul_le_mul_of_nonneg_left (hmb x).2 hM.le) (by norm_num)
  have hI2 : Integrable (fun x => d.M * gain d x * m d 3 x) (freeMeasure d.D) := by
    refine integrable_of_bdd (C := d.M * 16) ((measurable_const.mul hg).mul hmeas) ?_
    intro x
    have g0 := (gain_bd d x).1
    have g2 := (gain_bd d x).2
    have m0 := (hmb x).1
    have m8 := (hmb x).2
    have h1 : gain d x * m d 3 x ≤ 2 * 8 := mul_le_mul g2 m8 m0 (by norm_num)
    have h2 : d.M * (gain d x * m d 3 x) ≤ d.M * 16 :=
      mul_le_mul_of_nonneg_left (by linarith) hM.le
    have h3 : 0 ≤ d.M * gain d x * m d 3 x := mul_nonneg (mul_nonneg hM.le g0) m0
    rw [abs_of_nonneg h3]
    calc d.M * gain d x * m d 3 x = d.M * (gain d x * m d 3 x) := by ring
      _ ≤ d.M * 16 := h2
  have hJ1 : ∫ _x in cdfBand d.D i, (1 : ℝ) ∂(freeMeasure d.D) =
      (freeMeasure d.D).real (cdfBand d.D i) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  have hMint : d.M * (∫ x in cdfBand d.D i, m d 3 x ∂(freeMeasure d.D)) ≤ t * A := by
    have e : d.M * (t * A / d.M) = t * A := by field_simp
    have := mul_le_mul_of_nonneg_left hcube' hM.le
    linarith
  have hJ2 : ∫ x in cdfBand d.D i, (d.M * m d 3 x) ^ (2 / 3 : ℝ) ∂(freeMeasure d.D) ≤
      2 * v * A ^ 2 + t := by
    have hglob : ∀ x, (d.M * m d 3 x) ^ (2 / 3 : ℝ) ≤ A ^ 2 + (d.M * m d 3 x) / A := fun x =>
      rpow23_le _ _ (mul_nonneg hM.le (hmb x).1) hvA
    calc ∫ x in cdfBand d.D i, (d.M * m d 3 x) ^ (2 / 3 : ℝ) ∂(freeMeasure d.D)
        ≤ ∫ x in cdfBand d.D i, (A ^ 2 + (d.M * m d 3 x) / A) ∂(freeMeasure d.D) :=
          setIntegral_mono_on hI1.integrableOn
            ((integrable_const (A ^ 2)).add ((hIm.const_mul d.M).div_const A)).integrableOn
            hBm (fun x _ => hglob x)
      _ = (freeMeasure d.D).real (cdfBand d.D i) * A ^ 2 +
            (d.M * ∫ x in cdfBand d.D i, m d 3 x ∂(freeMeasure d.D)) / A := by
          rw [integral_add (integrable_const (A ^ 2)).integrableOn
              ((hIm.const_mul d.M).div_const A).integrableOn,
            setIntegral_const, smul_eq_mul, integral_div, integral_const_mul]
      _ ≤ 2 * v * A ^ 2 + t := by
          have h1 : (freeMeasure d.D).real (cdfBand d.D i) * A ^ 2 ≤ 2 * v * A ^ 2 :=
            mul_le_mul_of_nonneg_right hmass (sq_nonneg A)
          have h2 : (d.M * ∫ x in cdfBand d.D i, m d 3 x ∂(freeMeasure d.D)) / A ≤ t := by
            rw [div_le_iff₀ hvA]
            exact hMint
          linarith
  have hJ3 : ∫ x in cdfBand d.D i, d.M * gain d x * m d 3 x ∂(freeMeasure d.D) ≤
      (2 + 8 * d.R) * (v + d.Δ) * (t * A) := by
    calc ∫ x in cdfBand d.D i, d.M * gain d x * m d 3 x ∂(freeMeasure d.D)
        ≤ ∫ x in cdfBand d.D i, (2 + 8 * d.R) * (v + d.Δ) * (d.M * m d 3 x)
            ∂(freeMeasure d.D) := by
          refine setIntegral_mono_on hI2.integrableOn
            (((hIm.const_mul d.M).const_mul _)).integrableOn hBm ?_
          intro x hx
          have h0 : 0 ≤ d.M * m d 3 x := mul_nonneg hM.le (hmb x).1
          have := mul_le_mul_of_nonneg_right (hGain x hx) h0
          calc d.M * gain d x * m d 3 x = gain d x * (d.M * m d 3 x) := by ring
            _ ≤ (2 + 8 * d.R) * (v + d.Δ) * (d.M * m d 3 x) := this
      _ = (2 + 8 * d.R) * (v + d.Δ) * (d.M * ∫ x in cdfBand d.D i, m d 3 x ∂(freeMeasure d.D)) := by
          rw [integral_const_mul, integral_const_mul]
      _ ≤ (2 + 8 * d.R) * (v + d.Δ) * (t * A) :=
          mul_le_mul_of_nonneg_left hMint (mul_nonneg (by linarith) (by linarith))
  have hI12 : Integrable (fun x => (1 : ℝ) + (d.M * m d 3 x) ^ (2 / 3 : ℝ))
      (freeMeasure d.D) := (integrable_const (1 : ℝ)).add hI1
  have hsplit : ∫ x in cdfBand d.D i, weight d x ∂(freeMeasure d.D) =
      (freeMeasure d.D).real (cdfBand d.D i) +
        ∫ x in cdfBand d.D i, (d.M * m d 3 x) ^ (2 / 3 : ℝ) ∂(freeMeasure d.D) +
        ∫ x in cdfBand d.D i, d.M * gain d x * m d 3 x ∂(freeMeasure d.D) := by
    have e : ∫ x in cdfBand d.D i, weight d x ∂(freeMeasure d.D) =
        ∫ x in cdfBand d.D i, ((1 : ℝ) + (d.M * m d 3 x) ^ (2 / 3 : ℝ)) +
          d.M * gain d x * m d 3 x ∂(freeMeasure d.D) := rfl
    rw [e, integral_add hI12.integrableOn hI2.integrableOn,
      integral_add (integrable_const (1 : ℝ)).integrableOn hI1.integrableOn, hJ1]
  have eA : (v + d.Δ) * A = v + 2 * d.Δ + d.Δ * (A - 1) := by
    linear_combination hvA'
  have eB : 2 * v * A ^ 2 = 2 * v + 4 * d.Δ + 2 * (d.Δ * (A - 1)) := by
    linear_combination (2 + 2 * A) * hvA'
  have hQ : d.Δ * (A - 1) ≤ d.Δ ^ 2 / d.D.s := by
    have e : d.Δ * (A - 1) = d.Δ ^ 2 / v := by
      rw [← hA]
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hs0 hlo
  have hG2 : d.Δ ^ 2 ≤ d.Δ ^ 2 / d.D.s := by
    rw [le_div_iff₀ hs0]
    nlinarith [sq_nonneg d.Δ]
  have hΔG : d.Δ ≤ 1 + d.Δ ^ 2 / d.D.s := by
    nlinarith [sq_nonneg (d.Δ - 1)]
  have hG0 : 0 ≤ d.Δ ^ 2 / d.D.s := div_nonneg (sq_nonneg _) hs0.le
  rw [hsplit]
  exact band_arith v d.Δ A t d.R (d.Δ ^ 2 / d.D.s) _ _ _ hhi ht hR1 hG0 hΔG hQ eA eB
    hmass hJ2 hJ3

private theorem card_le_log (d : Row) (hβ : 1 < d.β) :
    ((cutBandIndices d.D.s).card : ℝ) ≤
      (1 + (1 + Real.log d.β) / Real.log 2) * logSize d.D.N := by
  have hs0 : 0 < d.D.s := d.D.floorRange.1
  have hs1 : d.D.s ≤ 1 := by linarith [d.D.floorRange.2]
  have hcard := card_cut_le d.D.s hs0 hs1
  have hN : (1 : ℝ) ≤ (d.D.N : ℝ) := Nat.one_le_cast.mpr d.D.positiveSize
  have hNpos : (0 : ℝ) < (d.D.N : ℝ) := by linarith
  have hβpos : (0 : ℝ) < d.β := by linarith
  have hlog : Real.log d.D.s⁻¹ = 4 / 25 * Real.log (d.D.N : ℝ) + Real.log d.β := by
    rw [d.geo.floor_eq]
    simp only [SKUpper.scheduledFloor, SKUpper.scheduledTilt]
    rw [Real.log_inv, Real.log_div (by positivity) hβpos.ne', Real.log_rpow hNpos]
    ring
  have hlogN : Real.log (d.D.N : ℝ) ≤ logSize d.D.N := by
    unfold logSize
    have := Real.log_le_log hNpos (by linarith : (d.D.N : ℝ) ≤ 2 + d.D.N)
    linarith
  have hlogN0 : 0 ≤ Real.log (d.D.N : ℝ) := Real.log_nonneg hN
  have hlogβ : 0 ≤ Real.log d.β := Real.log_nonneg hβ.le
  have hL1 : 1 ≤ logSize d.D.N := by
    unfold logSize
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + d.D.N)
    linarith
  have hnum : 4 / 25 * Real.log (d.D.N : ℝ) + Real.log d.β ≤
      logSize d.D.N * (1 + Real.log d.β) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL1) hlogβ]
  have hlogb : Real.logb 2 d.D.s⁻¹ ≤ logSize d.D.N * (1 + Real.log d.β) / Real.log 2 := by
    unfold Real.logb
    rw [hlog]
    exact div_le_div_of_nonneg_right hnum (Real.log_pos one_lt_two).le
  have h2 : (1 + (1 + Real.log d.β) / Real.log 2) * logSize d.D.N =
      logSize d.D.N + logSize d.D.N * (1 + Real.log d.β) / Real.log 2 := by
    ring
  linarith [hcard, hlogb, hL1, h2]

private theorem weight_ge_one {d : Row} {t : ℝ} (hb : Base d) (hm : Moments d t) (x : Level) :
    1 ≤ weight d x := by
  have hM : 0 < d.M := hb.signs.1
  have h1 : 0 ≤ (d.M * m d 3 x) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg hM.le (m_bd hm x).1) _
  have h2 : 0 ≤ d.M * gain d x * m d 3 x :=
    mul_nonneg (mul_nonneg hM.le (gain_bd d x).1) (m_bd hm x).1
  unfold weight
  linarith

private theorem weight_meas {d : Row} {t : ℝ} (hm : Moments d t) :
    Measurable (fun x => weight d x) := by
  have hmeas : Measurable (fun x => m d 3 x) := (hm.bound 3).1
  have hg : Measurable (fun x => gain d x) := (cdf_meas d.D).add (vm_meas d.D d.geo.clock)
  exact (measurable_const.add ((measurable_const.mul hmeas).pow_const _)).add
    ((measurable_const.mul hg).mul hmeas)

private theorem weight_integrable {d : Row} {t : ℝ} (hb : Base d) (hm : Moments d t) :
    Integrable (fun x => weight d x) (freeMeasure d.D) := by
  have : IsFiniteMeasure (freeMeasure d.D) := freeFinite d.D
  have hM : 0 < d.M := hb.signs.1
  have hmeas : Measurable (fun x => m d 3 x) := (hm.bound 3).1
  have hg : Measurable (fun x => gain d x) := (cdf_meas d.D).add (vm_meas d.D d.geo.clock)
  have hI1 : Integrable (fun x => (d.M * m d 3 x) ^ (2 / 3 : ℝ)) (freeMeasure d.D) := by
    refine integrable_of_bdd (C := (d.M * 8) ^ (2 / 3 : ℝ))
      ((measurable_const.mul hmeas).pow_const _) ?_
    intro x
    have h0 : 0 ≤ d.M * m d 3 x := mul_nonneg hM.le (m_bd hm x).1
    rw [abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_rpow h0 (mul_le_mul_of_nonneg_left (m_bd hm x).2 hM.le) (by norm_num)
  have hI2 : Integrable (fun x => d.M * gain d x * m d 3 x) (freeMeasure d.D) := by
    refine integrable_of_bdd (C := d.M * 16) ((measurable_const.mul hg).mul hmeas) ?_
    intro x
    have g0 := (gain_bd d x).1
    have g2 := (gain_bd d x).2
    have m0 := (m_bd hm x).1
    have m8 := (m_bd hm x).2
    have h1 : gain d x * m d 3 x ≤ 2 * 8 := mul_le_mul g2 m8 m0 (by norm_num)
    have h2 : d.M * (gain d x * m d 3 x) ≤ d.M * 16 :=
      mul_le_mul_of_nonneg_left (by linarith) hM.le
    have h3 : 0 ≤ d.M * gain d x * m d 3 x := mul_nonneg (mul_nonneg hM.le g0) m0
    rw [abs_of_nonneg h3]
    calc d.M * gain d x * m d 3 x = d.M * (gain d x * m d 3 x) := by ring
      _ ≤ d.M * 16 := h2
  have hI12 : Integrable (fun x => (1 : ℝ) + (d.M * m d 3 x) ^ (2 / 3 : ℝ))
      (freeMeasure d.D) := (integrable_const (1 : ℝ)).add hI1
  exact hI12.add hI2

private theorem price_core {d : Row} {t : ℝ} (hb : Base d) (hm : Moments d t) (ht : 1 ≤ t) :
    ∫ x, weight d x ∂(freeMeasure d.D) ≤
      ((cutBandIndices d.D.s).card : ℝ) * ((15 + 24 * d.R) * t * (1 + d.Δ ^ 2 / d.D.s)) := by
  have : IsFiniteMeasure (freeMeasure d.D) := freeFinite d.D
  have hs0 : 0 < d.D.s := d.D.floorRange.1
  have hs1 : d.D.s ≤ 1 := by linarith [d.D.floorRange.2]
  have hW : Integrable (fun x => weight d x) (freeMeasure d.D) := weight_integrable hb hm
  have hind : ∀ i ∈ cutBandIndices d.D.s,
      Integrable ((cdfBand d.D i).indicator (fun y => weight d y)) (freeMeasure d.D) :=
    fun i _ => hW.indicator (band_meas d.D i)
  have hpt : ∀ x, weight d x ≤
      ∑ i ∈ cutBandIndices d.D.s, (cdfBand d.D i).indicator (fun y => weight d y) x := by
    intro x
    obtain ⟨i, hi, hx⟩ := cover d.D x
    have hnn : ∀ j ∈ cutBandIndices d.D.s,
        0 ≤ (cdfBand d.D j).indicator (fun y => weight d y) x := fun j _ =>
      Set.indicator_nonneg (fun y _ => by linarith [weight_ge_one (t := t) hb hm y]) x
    calc weight d x = (cdfBand d.D i).indicator (fun y => weight d y) x :=
          (Set.indicator_of_mem hx _).symm
      _ ≤ ∑ j ∈ cutBandIndices d.D.s, (cdfBand d.D j).indicator (fun y => weight d y) x :=
          Finset.single_le_sum hnn hi
  have hmono : ∫ x, weight d x ∂(freeMeasure d.D) ≤
      ∫ x, ∑ i ∈ cutBandIndices d.D.s, (cdfBand d.D i).indicator (fun y => weight d y) x
        ∂(freeMeasure d.D) :=
    integral_mono hW (integrable_finsetSum _ hind) hpt
  rw [integral_finsetSum _ hind] at hmono
  have hsum : ∑ i ∈ cutBandIndices d.D.s,
      ∫ x, (cdfBand d.D i).indicator (fun y => weight d y) x ∂(freeMeasure d.D) ≤
      ∑ _i ∈ cutBandIndices d.D.s, (15 + 24 * d.R) * t * (1 + d.Δ ^ 2 / d.D.s) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [integral_indicator (band_meas d.D i)]
    have hlo : d.D.s ≤ bandValue d.D.s i := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      change d.D.s ≤ (2 : ℝ) ^ i * d.D.s
      nlinarith
    have hhi : bandValue d.D.s i ≤ 1 := (mem_cut d.D.s hs0 hs1 i).mp hi
    exact band_price d t hb hm ht i hlo hhi
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith [hmono, hsum]

private theorem final_arith (c0 P t : ℝ) (hc0 : 0 ≤ c0) (hP : 1 ≤ P)
    (ht : (c0 + 1) * P ≤ t) (ht0 : 0 ≤ t) : c0 * t * P ≤ t ^ 3 := by
  have hY : 1 ≤ (c0 + 1) * P := by nlinarith
  have hY0 : 0 ≤ (c0 + 1) * P := by linarith
  have hsq : ((c0 + 1) * P) * ((c0 + 1) * P) ≤ t * t := mul_self_le_mul_self hY0 ht
  have h2 : c0 * P ≤ t * t := by nlinarith
  calc c0 * t * P = t * (c0 * P) := by ring
    _ ≤ t * (t * t) := mul_le_mul_of_nonneg_left h2 ht0
    _ = t ^ 3 := by ring

public theorem TaylorWeight : SKSharp.Long.Taylor.WeightStatement := by
  intro β hβ K R hR
  refine ⟨(1 + (1 + Real.log β) / Real.log 2) * (15 + 24 * R) * (1 + R) + 1, R + 1, ?_,
    by linarith, Filter.Eventually.of_forall ?_⟩
  · have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ.le
    have h2 : 0 ≤ (1 + Real.log β) / Real.log 2 :=
      div_nonneg (by linarith) (Real.log_pos one_lt_two).le
    have h3 : 0 ≤ (1 + (1 + Real.log β) / Real.log 2) * (15 + 24 * R) * (1 + R) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · intro n d hdβ _ hdR hdN t hcL hb hm
    subst hdN
    have hβd : 1 < d.β := by rw [hdβ]; exact hβ
    have hL1 : 1 ≤ logSize d.D.N := by
      unfold logSize
      have := Real.log_nonneg (by linarith [(Nat.cast_nonneg d.D.N : (0 : ℝ) ≤ d.D.N)] :
        (1 : ℝ) ≤ 2 + d.D.N)
      linarith
    have hP1 : 1 ≤ logSize d.D.N ^ (R + 1) := Real.one_le_rpow hL1 (by linarith)
    have ht0 : 0 ≤ t := by
      have h0 : 0 ≤ (1 + (1 + Real.log β) / Real.log 2) * (15 + 24 * R) * (1 + R) := by
        have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ.le
        have h2 : 0 ≤ (1 + Real.log β) / Real.log 2 :=
          div_nonneg (by linarith) (Real.log_pos one_lt_two).le
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      nlinarith
    have ht1 : 1 ≤ t := by
      have h0 : 0 ≤ (1 + (1 + Real.log β) / Real.log 2) * (15 + 24 * R) * (1 + R) := by
        have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ.le
        have h2 : 0 ≤ (1 + Real.log β) / Real.log 2 :=
          div_nonneg (by linarith) (Real.log_pos one_lt_two).le
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      nlinarith
    have hcard := card_le_log d hβd
    rw [hdβ] at hcard
    have hfl := d.floorBound
    rw [hdR] at hfl
    have hcore := price_core (t := t) hb hm ht1
    rw [hdR] at hcore
    have hLR : 1 ≤ logSize d.D.N ^ R := Real.one_le_rpow hL1 (by linarith)
    have hP : logSize d.D.N ^ (R + 1) = logSize d.D.N ^ R * logSize d.D.N := by
      rw [Real.rpow_add (by linarith : (0 : ℝ) < logSize d.D.N), Real.rpow_one]
    have hE : 1 + d.Δ ^ 2 / d.D.s ≤ (1 + R) * logSize d.D.N ^ R := by
      have e : (1 + R) * logSize d.D.N ^ R = logSize d.D.N ^ R + R * logSize d.D.N ^ R := by ring
      linarith
    have hK1t : 0 ≤ (15 + 24 * R) * t := mul_nonneg (by linarith) ht0
    have hKL : 0 ≤ (1 + (1 + Real.log β) / Real.log 2) * logSize d.D.N := by
      have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ.le
      have h2 : 0 ≤ (1 + Real.log β) / Real.log 2 :=
        div_nonneg (by linarith) (Real.log_pos one_lt_two).le
      exact mul_nonneg (by linarith) (by linarith)
    have hX0 : 0 ≤ (15 + 24 * R) * t * (1 + d.Δ ^ 2 / d.D.s) :=
      mul_nonneg hK1t (by
        have : 0 ≤ d.Δ ^ 2 / d.D.s := div_nonneg (sq_nonneg _) d.D.floorRange.1.le
        linarith)
    have step1 := mul_le_mul_of_nonneg_right hcard hX0
    have step2 : (1 + (1 + Real.log β) / Real.log 2) * logSize d.D.N *
        ((15 + 24 * R) * t * (1 + d.Δ ^ 2 / d.D.s)) ≤
        (1 + (1 + Real.log β) / Real.log 2) * logSize d.D.N *
        ((15 + 24 * R) * t * ((1 + R) * logSize d.D.N ^ R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hK1t) hKL
    have hfinal : ∫ x, weight d x ∂(freeMeasure d.D) ≤
        ((1 + (1 + Real.log β) / Real.log 2) * (15 + 24 * R) * (1 + R)) * t *
          logSize d.D.N ^ (R + 1) := by
      rw [hP]
      calc ∫ x, weight d x ∂(freeMeasure d.D)
          ≤ ((cutBandIndices d.D.s).card : ℝ) * ((15 + 24 * R) * t * (1 + d.Δ ^ 2 / d.D.s)) := hcore
        _ ≤ (1 + (1 + Real.log β) / Real.log 2) * logSize d.D.N *
            ((15 + 24 * R) * t * (1 + d.Δ ^ 2 / d.D.s)) := step1
        _ ≤ (1 + (1 + Real.log β) / Real.log 2) * logSize d.D.N *
            ((15 + 24 * R) * t * ((1 + R) * logSize d.D.N ^ R)) := step2
        _ = ((1 + (1 + Real.log β) / Real.log 2) * (15 + 24 * R) * (1 + R)) * t *
            (logSize d.D.N ^ R * logSize d.D.N) := by ring
    have hc0 : 0 ≤ (1 + (1 + Real.log β) / Real.log 2) * (15 + 24 * R) * (1 + R) := by
      have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ.le
      have h2 : 0 ≤ (1 + Real.log β) / Real.log 2 :=
        div_nonneg (by linarith) (Real.log_pos one_lt_two).le
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    refine ⟨fun x => weight_ge_one hb hm x, weight_meas hm, weight_integrable hb hm, ?_⟩
    exact hfinal.trans (final_arith _ _ t hc0 hP1 hcL ht0)

end SKSharp.Long.Proofs
