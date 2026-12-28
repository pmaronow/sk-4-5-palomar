module
public import SKUpper.Statements.II.DepartureProjectionParts
public import SKUpper.Statements.II.RankCoefficientExpansionParts

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical

namespace SKUpper

private theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ᵐ x ∂μ, |f x| ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hC)

private theorem integrableOn_openInterval {f : ℝ → ℝ} (hf : Measurable f)
    {a b C : ℝ} (hC : ∀ x ∈ Ioo a b, |f x| ≤ C) : IntegrableOn f (Ioo a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr (measure_Ioo_lt_top (μ := volume)).ne
  exact integrable_of_abs_le hf ((ae_restrict_mem measurableSet_Ioo).mono hC)

private theorem abs_integral_openInterval_le {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hC : ∀ x ∈ Ioo a b, |f x| ≤ C) :
    |∫ x in Ioo a b, f x| ≤ C * (b - a) := by
  simpa only [Real.norm_eq_abs, Real.volume_real_Ioo_of_le hab] using
    (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo a b)
      (f := f) measure_Ioo_lt_top (by simpa only [Real.norm_eq_abs] using hC))

private def cellWidth (D : Trial) (j : ℕ) : ℝ := (1 - D.s) / (2 : ℝ) ^ j

private theorem cellWidth_pos (D : Trial) (j : ℕ) : 0 < cellWidth D j :=
  div_pos (by linarith [D.floorRange.2]) (by positivity)

private theorem cellWidth_succ (D : Trial) (j : ℕ) :
    cellWidth D (j + 1) = cellWidth D j / 2 := by
  simp only [cellWidth, pow_succ, div_div]

private theorem cast_mul_width (D : Trial) (j : ℕ) :
    ((2 ^ j : ℕ) : ℝ) * cellWidth D j = 1 - D.s := by
  rw [Nat.cast_pow, Nat.cast_ofNat, cellWidth, mul_div_cancel₀]
  exact pow_ne_zero _ (by norm_num)

private theorem add_half_twice (a d : ℝ) : a + d / 2 + d / 2 = a + d := by ring

private def cellAverage (f : ℝ → ℝ) (a d : ℝ) : ℝ :=
  (∫ x in Ioo a (a + d), f x) / d

private theorem cellAverage_sub_le {f : ℝ → ℝ} {a d c C : ℝ} (hd : 0 < d)
    (hf : IntegrableOn f (Ioo a (a + d)))
    (hC : ∀ x ∈ Ioo a (a + d), |f x - c| ≤ C) : |cellAverage f a d - c| ≤ C := by
  have ha : a ≤ a + d := by linarith
  have hc : IntegrableOn (fun _ : ℝ => c) (Ioo a (a + d)) :=
    integrableOn_const (measure_Ioo_lt_top (μ := volume)).ne
  have hlen : a + d - a = d := by ring
  have hsub : (∫ x in Ioo a (a + d), f x - c) = (∫ x in Ioo a (a + d), f x) - d * c := by
    rw [integral_sub hf hc, setIntegral_const, Real.volume_real_Ioo_of_le ha, hlen, smul_eq_mul]
  have hdiff : cellAverage f a d - c = (∫ x in Ioo a (a + d), (f x - c)) / d := by
    rw [cellAverage, hsub]
    field_simp
  rw [hdiff, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  simpa only [hlen] using abs_integral_openInterval_le ha hC

private theorem cellAverage_split {f : ℝ → ℝ} (hf : Measurable f) {S : ℝ}
    (hS : ∀ x, |f x| ≤ S) (a : ℝ) {d : ℝ} (hd : 0 < d) :
    cellAverage f a d = (cellAverage f a (d / 2) + cellAverage f (a + d / 2) (d / 2)) / 2 := by
  have h₁ : a ≤ a + d / 2 := by linarith
  have h₂ : a + d / 2 ≤ a + d := by linarith
  have hInt (b c : ℝ) (hbc : b ≤ c) : IntervalIntegrable f volume b c :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hbc).mpr
      (integrableOn_openInterval hf (fun x _ => hS x))
  have h := intervalIntegral.integral_add_adjacent_intervals (hInt _ _ h₁) (hInt _ _ h₂)
  simp only [intervalIntegral.integral_of_le h₁, intervalIntegral.integral_of_le h₂,
    intervalIntegral.integral_of_le (h₁.trans h₂), integral_Ioc_eq_integral_Ioo] at h
  rw [cellAverage, cellAverage, cellAverage, add_half_twice, ← h]
  field_simp

private theorem rankContrast_halves (D : Trial) {I : Type} (k : I → ℝ → ℝ) (j h : ℕ) (i : I) :
    let d := cellWidth D j
    let a := (h : ℝ) * d
    rankContrast D.s k (some j) h i =
      (cellAverage (k i) a (d / 2) - cellAverage (k i) (a + d / 2) (d / 2)) / 2 := by
  have hd := (cellWidth_pos D j).ne'
  simp only [rankContrast, cellAverage, cellWidth, add_half_twice] at hd ⊢
  field_simp

private theorem variation_le_of_sums {f : ℝ → ℝ} {R : ℝ}
    (h : ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t →
      ∑ i ∈ Finset.range n, |f (t (i + 1)) - f (t i)| ≤ R) :
    eVariationOn f univ ≤ ENNReal.ofReal R := by
  apply iSup_le
  rintro ⟨n, ⟨t, ht, _⟩⟩
  simp_rw [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h n t ht)

private def cellVariation (f : ℝ → ℝ) (a d : ℝ) : ℝ :=
  (eVariationOn f (Icc a (a + d))).toReal

private theorem abs_sub_le_cellVariation {f : ℝ → ℝ} {R a d x y : ℝ}
    (hR : eVariationOn f univ ≤ ENNReal.ofReal R)
    (hx : x ∈ Icc a (a + d)) (hy : y ∈ Icc a (a + d)) : |f x - f y| ≤ cellVariation f a d := by
  have hfin : BoundedVariationOn f (Icc a (a + d)) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((eVariationOn.mono f (subset_univ _)).trans hR)
  exact (Real.dist_eq _ _).symm ▸ hfin.dist_le hx hy

private theorem sum_cellVariation_le {f : ℝ → ℝ} {R d : ℝ}
    (hR : eVariationOn f univ ≤ ENNReal.ofReal R) (hR₀ : 0 ≤ R) (hd : 0 ≤ d) (n : ℕ) :
    ∑ h ∈ Finset.range n, cellVariation f ((h : ℝ) * d) d ≤ R := by
  have hmono : Monotone (fun h : ℕ => (h : ℝ) * d) :=
    fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hd
  have hsum : ∑ h ∈ Finset.range n, eVariationOn f (Icc ((h : ℝ) * d) ((h : ℝ) * d + d)) =
      eVariationOn f (Icc (0 * d) ((n : ℝ) * d)) := by
    simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      eVariationOn.sum' f (n := n) hmono
  have hfin (a b : ℝ) : eVariationOn f (Icc a b) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((eVariationOn.mono f (subset_univ _)).trans hR)
  simp only [cellVariation]
  rw [← ENNReal.toReal_sum (s := Finset.range n)
    (fun h _ => hfin ((h : ℝ) * d) ((h : ℝ) * d + d)), hsum]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((eVariationOn.mono f (subset_univ _)).trans hR)).trans_eq (ENNReal.toReal_ofReal hR₀)

private theorem measurableSet_rankBand (D : Trial) (band : ℕ) :
    MeasurableSet {w | freeQuantile D w ∈ cdfBand D band} := by
  have h : Measurable (fun w => cdf D (freeQuantile D w)) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp
      (measurable_subtype_coe.comp (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s))
  let v := bandValue D.s band
  change MeasurableSet ({_w : ℝ | v ≤ 1} ∩ ({w | v ≤ cdf D (freeQuantile D w)} ∩
    ({w | cdf D (freeQuantile D w) < 2 * v} ∪
      ({_w : ℝ | 1 < 2 * v} ∩ {w | cdf D (freeQuantile D w) = 1}))))
  exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const h).inter
    ((measurableSet_lt h measurable_const).union
      ((MeasurableSet.const _).inter (measurableSet_eq_fun h measurable_const))))

private theorem measurable_rankBasis (D : Trial) (band : ℕ) (u : Option ℕ) (h : ℕ) :
    Measurable (rankBasis D band u h) := by
  have hb := (measurableSet_rankBand D band).compl
  cases u with
  | none =>
    exact Measurable.ite hb measurable_const
      (Measurable.ite measurableSet_Ioo measurable_const measurable_const)
  | some j =>
    exact Measurable.ite hb measurable_const
      (Measurable.ite measurableSet_Ioo measurable_const
        (Measurable.ite measurableSet_Ioo measurable_const measurable_const))

private theorem abs_rankBasis_le (D : Trial) (band : ℕ) (u : Option ℕ) (h : ℕ) (w : ℝ) :
    |rankBasis D band u h w| ≤ 1 := by
  cases u <;> simp only [rankBasis] <;> split_ifs <;> norm_num

private theorem sum_rankCells (j : ℕ) (g : ℕ → ℝ) :
    ((rankCells (some j)).map g).sum = ∑ h ∈ Finset.range (2 ^ j), g h := by
  have sum_range (n : ℕ) : ((List.range n).map g).sum = ∑ h ∈ Finset.range n, g h := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  exact sum_range _

private theorem rankExpansion_zero (D : Trial) (band : ℕ) {I : Type}
    (k : I → ℝ → ℝ) (i : I) (w : ℝ) :
    rankExpansion D band 0 k i w = rankContrast D.s k none 0 i * rankBasis D band none 0 w := by
  simp [rankExpansion, rankCells]

private theorem rankExpansion_succ (D : Trial) (band j : ℕ) {I : Type}
    (k : I → ℝ → ℝ) (i : I) (w : ℝ) :
    rankExpansion D band (j + 1) k i w = rankExpansion D band j k i w +
      ∑ h ∈ Finset.range (2 ^ j), rankContrast D.s k (some j) h i * rankBasis D band (some j) h w := by
  unfold rankExpansion
  rw [List.range_succ, List.map_append, ← List.cons_append, List.map_append, List.sum_append]
  simp only [List.map_singleton, List.sum_singleton, sum_rankCells]

private theorem measurable_rankExpansion (D : Trial) (band j : ℕ) {I : Type}
    (k : I → ℝ → ℝ) (i : I) : Measurable (rankExpansion D band j k i) := by
  induction j with
  | zero =>
    change Measurable (fun w => rankExpansion D band 0 k i w)
    simp_rw [rankExpansion_zero]
    exact measurable_const.mul (measurable_rankBasis D band none 0)
  | succ j ih =>
    change Measurable (fun w => rankExpansion D band (j + 1) k i w)
    simp_rw [rankExpansion_succ]
    exact ih.add (Finset.measurable_fun_sum _ fun h _ =>
      measurable_const.mul (measurable_rankBasis D band (some j) h))

private theorem rankExpansion_off_band (D : Trial) (band j : ℕ) {I : Type}
    (k : I → ℝ → ℝ) (i : I) {w : ℝ} (hw : freeQuantile D w ∉ cdfBand D band) :
    rankExpansion D band j k i w = 0 := by
  induction j with
  | zero => simp [rankExpansion_zero, rankBasis, hw]
  | succ j ih => simp [rankExpansion_succ, rankBasis, hw, ih]

private theorem rankDepth_eq_single (D : Trial) (band j : ℕ) {I : Type}
    (k : I → ℝ → ℝ) (i : I) {h : ℕ} (hh : h < 2 ^ j) {w : ℝ}
    (hw : w ∈ Ioo ((h : ℝ) * cellWidth D j) ((h : ℝ) * cellWidth D j + cellWidth D j)) :
    (∑ g ∈ Finset.range (2 ^ j), rankContrast D.s k (some j) g i * rankBasis D band (some j) g w) =
      rankContrast D.s k (some j) h i * rankBasis D band (some j) h w := by
  apply Finset.sum_eq_single_of_mem h (Finset.mem_range.mpr hh)
  intro g _ hgh
  let d := cellWidth D j
  have hd := cellWidth_pos D j
  have hout : w ∉ Ioo ((g : ℝ) * d) ((g : ℝ) * d + d) := by
    intro hg
    rcases lt_or_gt_of_ne hgh with hlt | hlt
    · have hle : (g : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right hle hd.le
      linarith [hg.2, hw.1]
    · have hle : (h : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right hle hd.le
      linarith [hg.1, hw.2]
  change _ * (if freeQuantile D w ∉ cdfBand D band then 0 else
    if w ∈ Ioo ((g : ℝ) * d) ((g : ℝ) * d + d / 2) then 1 else
    if w ∈ Ioo ((g : ℝ) * d + d / 2) ((g : ℝ) * d + d) then -1 else 0) = 0
  have hleft : w ∉ Ioo ((g : ℝ) * d) ((g : ℝ) * d + d / 2) :=
    fun hx => hout ⟨hx.1, by linarith [hx.2]⟩
  have hright : w ∉ Ioo ((g : ℝ) * d + d / 2) ((g : ℝ) * d + d) :=
    fun hx => hout ⟨by linarith [hx.1], hx.2⟩
  simp [hleft, hright]

private theorem rankExpansion_on_cell (D : Trial) (band j : ℕ) {I : Type}
    (k : I → ℝ → ℝ) (i : I) (hf : Measurable (k i)) {S : ℝ} (hS : ∀ x, |k i x| ≤ S)
    {w : ℝ} (hband : freeQuantile D w ∈ cdfBand D band) {h : ℕ} (hh : h < 2 ^ j)
    (hw : w ∈ Ioo ((h : ℝ) * cellWidth D j) ((h : ℝ) * cellWidth D j + cellWidth D j)) :
    rankExpansion D band j k i w = cellAverage (k i) ((h : ℝ) * cellWidth D j) (cellWidth D j) := by
  induction j generalizing h with
  | zero =>
    have hzero : h = 0 := by simpa using hh
    subst h
    have hw' : w ∈ Ioo (0 : ℝ) (1 - D.s) := by simpa [cellWidth] using hw
    simp [rankExpansion_zero, rankBasis, hband, hw', rankContrast, cellAverage, cellWidth]
  | succ j ih =>
    let d := cellWidth D j
    have hd : 0 < d := cellWidth_pos D j
    rw [pow_succ] at hh
    obtain ⟨p, hp | hp⟩ := Nat.even_or_odd' h
    · subst h
      have hstart : ((2 * p : ℕ) : ℝ) * cellWidth D (j + 1) = (p : ℝ) * d := by
        rw [cellWidth_succ, Nat.cast_mul, Nat.cast_ofNat]; change 2 * (p : ℝ) * (d / 2) = _; ring
      rw [hstart, cellWidth_succ] at hw ⊢
      have hparent : w ∈ Ioo ((p : ℝ) * d) ((p : ℝ) * d + d) :=
        ⟨hw.1, by linarith [hw.2]⟩
      have hp' : p < 2 ^ j := by omega
      rw [rankExpansion_succ, rankDepth_eq_single D band j k i hp' hparent, ih hp' hparent,
        cellAverage_split hf hS _ hd, rankContrast_halves]
      have hb : rankBasis D band (some j) p w = 1 := by
        change (if freeQuantile D w ∉ cdfBand D band then (0 : ℝ) else
          if w ∈ Ioo ((p : ℝ) * d) ((p : ℝ) * d + d / 2) then 1 else _) = 1
        rw [ite_eq_right (not_not_intro hband), ite_eq_left hw]
      rw [hb]
      change ((cellAverage (k i) _ _ + cellAverage (k i) _ _) / 2) +
        ((cellAverage (k i) _ _ - cellAverage (k i) _ _) / 2) * 1 = _
      ring
    · subst h
      have hstart : ((2 * p + 1 : ℕ) : ℝ) * cellWidth D (j + 1) = (p : ℝ) * d + d / 2 := by
        rw [cellWidth_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        change (2 * (p : ℝ) + 1) * (d / 2) = _
        ring
      rw [hstart, cellWidth_succ] at hw ⊢
      have hright : w ∈ Ioo ((p : ℝ) * d + d / 2) ((p : ℝ) * d + d) := by
        simpa only [← show d / 2 = cellWidth D j / 2 from rfl, add_half_twice] using hw
      have hparent : w ∈ Ioo ((p : ℝ) * d) ((p : ℝ) * d + d) :=
        ⟨by linarith [hright.1], hright.2⟩
      have hp' : p < 2 ^ j := by omega
      rw [rankExpansion_succ, rankDepth_eq_single D band j k i hp' hparent, ih hp' hparent,
        cellAverage_split hf hS _ hd, rankContrast_halves]
      have hleft : w ∉ Ioo ((p : ℝ) * d) ((p : ℝ) * d + d / 2) :=
        fun hw' => (not_lt_of_ge hright.1.le) hw'.2
      have hb : rankBasis D band (some j) p w = -1 := by
        change (if freeQuantile D w ∉ cdfBand D band then (0 : ℝ) else
          if w ∈ Ioo ((p : ℝ) * d) ((p : ℝ) * d + d / 2) then 1 else
          if w ∈ Ioo ((p : ℝ) * d + d / 2) ((p : ℝ) * d + d) then -1 else 0) = -1
        rw [ite_eq_right (not_not_intro hband), ite_eq_right hleft, ite_eq_left hright]
      rw [hb]
      change ((cellAverage (k i) _ _ + cellAverage (k i) _ _) / 2) +
        ((cellAverage (k i) _ _ - cellAverage (k i) _ _) / 2) * (-1) = _
      ring

private theorem abs_rankContrast_le_cellVariation (D : Trial) {I : Type}
    (k : I → ℝ → ℝ) (i : I) (j h : ℕ) (hf : Measurable (k i)) {S R : ℝ}
    (hS : ∀ x, |k i x| ≤ S) (hR : eVariationOn (k i) univ ≤ ENNReal.ofReal R) :
    |rankContrast D.s k (some j) h i| ≤
      cellVariation (k i) ((h : ℝ) * cellWidth D j) (cellWidth D j) := by
  let d := cellWidth D j
  let a := (h : ℝ) * d
  have hd : 0 < d := cellWidth_pos D j
  have hdiff (x : ℝ) (hx : x ∈ Icc a (a + d)) :
      |k i x - k i a| ≤ cellVariation (k i) a d :=
    abs_sub_le_cellVariation hR hx ⟨le_rfl, by linarith⟩
  have hleft := cellAverage_sub_le (a := a) (c := k i a) (half_pos hd)
    (integrableOn_openInterval hf (fun x _ => hS x))
    (fun x hx => hdiff x ⟨hx.1.le, by linarith [hx.2]⟩)
  have hright := cellAverage_sub_le (a := a + d / 2) (c := k i a) (half_pos hd)
    (integrableOn_openInterval hf (fun x _ => hS x))
    (fun x hx => hdiff x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [rankContrast_halves]
  change |(cellAverage (k i) a (d / 2) - cellAverage (k i) (a + d / 2) (d / 2)) / 2| ≤ _
  have htwo : (0 : ℝ) < 2 := by norm_num
  rw [abs_div, abs_of_pos htwo, div_le_iff₀ htwo]
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hleft
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hright
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem rankExpansion_error (D : Trial) (band j : ℕ) {I : Type}
    (k : I → ℝ → ℝ) (i : I) (hf : Measurable (k i)) {S R : ℝ}
    (hS : ∀ x, |k i x| ≤ S) (hR : eVariationOn (k i) univ ≤ ENNReal.ofReal R) (hR₀ : 0 ≤ R) :
    (∫ w, |(if freeQuantile D w ∈ cdfBand D band then k i w else 0) -
      rankExpansion D band j k i w| ∂freeRanks D.s) ≤ cellWidth D j * R := by
  let d := cellWidth D j
  have hd : 0 < d := cellWidth_pos D j
  let g : ℝ → ℝ := fun w => |(if freeQuantile D w ∈ cdfBand D band then k i w else 0) -
    rankExpansion D band j k i w|
  have hg : Measurable g := ((hf.ite (measurableSet_rankBand D band) measurable_const).sub
    (measurable_rankExpansion D band j k i)).abs
  have hg₀ (w : ℝ) : 0 ≤ g w := abs_nonneg _
  have hbound (h : ℕ) (hh : h < 2 ^ j) (w : ℝ)
      (hw : w ∈ Ioo ((h : ℝ) * d) ((h : ℝ) * d + d)) :
      |g w| ≤ cellVariation (k i) ((h : ℝ) * d) d := by
    rw [abs_of_nonneg (hg₀ w)]
    by_cases hband : freeQuantile D w ∈ cdfBand D band
    · change |(if _ then _ else _) - rankExpansion D band j k i w| ≤ _
      rw [ite_eq_left hband, rankExpansion_on_cell D band j k i hf hS hband hh hw, abs_sub_comm]
      exact cellAverage_sub_le hd (integrableOn_openInterval hf (fun x _ => hS x))
        (fun _ hx => abs_sub_le_cellVariation hR (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hw))
    · simp only [g, ite_eq_right hband, rankExpansion_off_band D band j k i hband, sub_self, abs_zero,
        cellVariation, ENNReal.toReal_nonneg]
  let a : ℕ → ℝ := fun h => (h : ℝ) * d
  have hsucc (h : ℕ) : a (h + 1) = a h + d := by simp [a, Nat.cast_add, add_mul]
  have hle (h : ℕ) : a h ≤ a (h + 1) := by rw [hsucc]; linarith
  have hInt (h : ℕ) (hh : h < 2 ^ j) : IntervalIntegrable g volume (a h) (a (h + 1)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (hle h)).mpr
    rw [hsucc]
    exact integrableOn_openInterval hg (hbound h hh)
  have hcell (h : ℕ) : (∫ w in a h..a (h + 1), g w) =
      ∫ w in Ioo (a h) (a h + d), g w := by
    rw [intervalIntegral.integral_of_le (hle h), integral_Ioc_eq_integral_Ioo, hsucc]
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hInt
  have ha₀ : a 0 = 0 := by simp [a]
  have haJ : a (2 ^ j) = 1 - D.s := cast_mul_width D j
  have hL : 0 ≤ 1 - D.s := by linarith [D.floorRange.2]
  simp_rw [hcell] at hsplit
  rw [ha₀, haJ, intervalIntegral.integral_of_le hL, integral_Ioc_eq_integral_Ioo] at hsplit
  change (∫ w in Ioo (0 : ℝ) (1 - D.s), g w) ≤ d * R
  rw [← hsplit]
  calc
    _ ≤ ∑ h ∈ Finset.range (2 ^ j), cellVariation (k i) (a h) d * d := by
      apply Finset.sum_le_sum
      intro h hh
      have hb := abs_integral_openInterval_le (a := a h) (b := a h + d) (by linarith)
        (hbound h (Finset.mem_range.mp hh))
      rw [show a h + d - a h = d by ring] at hb
      exact (le_abs_self _).trans hb
    _ = (∑ h ∈ Finset.range (2 ^ j), cellVariation (k i) (a h) d) * d := (Finset.sum_mul ..).symm
    _ ≤ R * d := mul_le_mul_of_nonneg_right (sum_cellVariation_le hR hR₀ hd.le _) hd.le
    _ = d * R := mul_comm _ _

private theorem rankCoefficientHaarWeights : RankCoefficientHaarWeightsStatement := by
  intro D band I _ S k b₀ hk
  obtain ⟨_, hkm, _, M, R, hM₀, hR₀, hMR, hM, hVar⟩ := hk
  have hsec (i : I) : Measurable (k i) := hkm.comp (measurable_const.prodMk measurable_id)
  have hR (i : I) : eVariationOn (k i) univ ≤ ENNReal.ofReal R := variation_le_of_sums (hVar i)
  refine ⟨?_, ?_, ?_⟩
  · have hInt (a b : ℝ) : Measurable (fun i => ∫ w in Ioo a b, k i w) :=
      (hkm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioo a b))).measurable
    intro u h _
    cases u with
    | none => exact (hInt 0 (1 - D.s)).div_const _
    | some j => exact ((hInt _ _).sub (hInt _ _)).div_const _
  · intro u i
    cases u with
    | none =>
      have hL : 0 < 1 - D.s := by linarith [D.floorRange.2]
      have hmean := abs_integral_openInterval_le (a := 0) hL.le (fun w _ => hM i w)
      simp only [rankCells, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        rankContrast, abs_div, abs_of_pos hL]
      exact ((div_le_iff₀ hL).mpr (by simpa only [sub_zero] using hmean)).trans (by linarith)
    | some j =>
      rw [sum_rankCells]
      calc
        _ ≤ ∑ h ∈ Finset.range (2 ^ j), cellVariation (k i) ((h : ℝ) * cellWidth D j) (cellWidth D j) :=
          Finset.sum_le_sum fun h _ => abs_rankContrast_le_cellVariation D k i j h (hsec i) (hM i) (hR i)
        _ ≤ R := sum_cellVariation_le (hR i) hR₀ (cellWidth_pos D j).le _
        _ ≤ b₀ := by linarith
  · intro j i
    have hL : 1 - D.s ≤ 1 := by linarith [D.floorRange.1]
    have hLR : (1 - D.s) * R ≤ b₀ := (mul_le_of_le_one_left hR₀ hL).trans (by linarith)
    calc
      _ ≤ cellWidth D j * R := rankExpansion_error D band j k i (hsec i) (hM i) (hR i) hR₀
      _ = ((1 - D.s) * R) / (2 : ℝ) ^ j := by unfold cellWidth; ring
      _ ≤ b₀ / (2 : ℝ) ^ j := div_le_div_of_nonneg_right hLR (by positivity)
      _ = b₀ * (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_mul_inv]

section Projection

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

private theorem integral_condExp_mul_eq (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration Level mΩ) (q : Level) {f r : Ω → ℝ}
    (hf : Integrable f P) (hr : Measurable r) (hrb : ∀ᵐ x ∂P, |r x| ≤ 1) :
    (∫ x, P[f | F q] x * r x ∂P) = ∫ x, f x * P[r | F q] x ∂P := by
  have hri : Integrable r P := integrable_of_abs_le hr hrb
  have hr' : StronglyMeasurable[F q] (P[r | F q]) := stronglyMeasurable_condExp
  have hrb' : ∀ᵐ x ∂P, |P[r | F q] x| ≤ 1 := ae_bdd_abs_condExp_of_ae_bdd_abs hrb
  have hfr : Integrable (P[f | F q] * r) P :=
    integrable_condExp.mul_bdd hr.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hrb)
  have hrf : Integrable (f * P[r | F q]) P :=
    hf.mul_bdd (hr'.mono (F.le q)).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hrb')
  calc
    _ = ∫ x, P[P[f | F q] * r | F q] x ∂P := (integral_condExp (F.le q)).symm
    _ = ∫ x, P[f | F q] x * P[r | F q] x ∂P :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hfr hri)
    _ = ∫ x, P[f * P[r | F q] | F q] x ∂P :=
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hr' hrf hf)).symm
    _ = _ := integral_condExp (F.le q)

private theorem integrable_weighted_family {μ : Measure ℝ} [IsFiniteMeasure μ]
    {P : Measure Ω} [IsFiniteMeasure P] {b : ℝ → ℝ} (hb : Measurable b)
    (hb₁ : ∀ w, |b w| ≤ 1) {A : ℝ → Ω → ℝ} {B : ℝ} (hA : Measurable (Function.uncurry A))
    (hB : ∀ w, ∀ᵐ x ∂P, |A w x| ≤ B) :
    Integrable (fun z : ℝ × Ω => b z.1 * A z.1 z.2) (μ.prod P) := by
  have h : Measurable (fun z : ℝ × Ω => b z.1 * A z.1 z.2) := (hb.comp measurable_fst).mul hA
  refine integrable_of_abs_le (C := B) h
    ((Measure.ae_prod_iff_ae_ae (measurableSet_le h.abs measurable_const)).mpr ?_)
  exact ae_of_all _ fun w => (hB w).mono fun x hx => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb₁ w)).trans hx

private theorem integral_family_mul {μ : Measure ℝ} [IsFiniteMeasure μ]
    {P : Measure Ω} [IsFiniteMeasure P] {A : ℝ × Ω → ℝ} (hA : Integrable A (μ.prod P))
    {r : Ω → ℝ} (hr : Measurable r) (hrb : ∀ᵐ x ∂P, |r x| ≤ 1) :
    (∫ x, (∫ w, A (w, x) ∂μ) * r x ∂P) = ∫ w, ∫ x, A (w, x) * r x ∂P ∂μ := by
  have h : ∀ᵐ z ∂μ.prod P, ‖r z.2‖ ≤ 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P)).ae
      (by simpa only [Real.norm_eq_abs] using hrb)
  have hAr : Integrable (fun z => A z * r z.2) (μ.prod P) :=
    hA.mul_bdd (hr.comp measurable_snd).aestronglyMeasurable h
  simpa only [integral_mul_const] using (integral_prod_symm _ hAr).symm.trans (integral_prod _ hAr)

private theorem condExp_weighted_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration Level mΩ)
    {b : ℝ → ℝ} (hb : Measurable b) (hb₁ : ∀ w, |b w| ≤ 1)
    {V : ℝ → Ω → ℝ} {W : ℝ → Level → Ω → ℝ} {B : ℝ}
    (hV : Measurable (Function.uncurry V)) (hVb : ∀ w, ∀ᵐ x ∂P, |V w x| ≤ B)
    (hW : JointProjectionVersion μ P F V B W) (q : Level) :
    (fun x => ∫ w, b w * W w q x ∂μ) =ᵐ[P] P[fun x => ∫ w, b w * V w x ∂μ | F q] := by
  obtain ⟨hWm, hWb, hWeq⟩ := hW
  have hWq : Measurable (Function.uncurry fun w x => W w q x) :=
    hWm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hWi : Integrable (fun z : ℝ × Ω => b z.1 * W z.1 q z.2) (μ.prod P) :=
    integrable_weighted_family hb hb₁ hWq (fun w => ae_of_all _ (hWb w q))
  have hVi : Integrable (fun z : ℝ × Ω => b z.1 * V z.1 z.2) (μ.prod P) :=
    integrable_weighted_family hb hb₁ hV hVb
  let H := fun x => ∫ w, b w * W w q x ∂μ
  let G := fun x => ∫ w, b w * V w x ∂μ
  have hH : Integrable H P := hWi.integral_prod_right
  have hG : Integrable G P := hVi.integral_prod_right
  change H =ᵐ[P] P[G | F q]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hH.integrableOn)
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
  intro E hE _
  let r := E.indicator (fun _ => (1 : ℝ))
  let R := P[r | F q]
  have hr : Measurable r := measurable_const.indicator hE
  have hrb : ∀ᵐ x ∂P, |r x| ≤ 1 := ae_of_all _ fun x => by
    by_cases hx : x ∈ E <;> simp [r, hx]
  have hR : Measurable R := (stronglyMeasurable_condExp.mono (F.le q)).measurable
  have hRb : ∀ᵐ x ∂P, |R x| ≤ 1 := ae_bdd_abs_condExp_of_ae_bdd_abs hrb
  have htest (f : Ω → ℝ) : (∫ x in E, f x ∂P) = ∫ x, f x * r x ∂P := by
    rw [← integral_indicator hE]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ E <;> simp [r, hx])
  calc
    _ = ∫ x, H x * r x ∂P := htest H
    _ = ∫ w, ∫ x, (b w * W w q x) * r x ∂P ∂μ := integral_family_mul hWi hr hrb
    _ = ∫ w, ∫ x, (b w * V w x) * R x ∂P ∂μ := by
      apply integral_congr_ae
      filter_upwards [hWeq] with w hw
      have hvw : Integrable (V w) P :=
        integrable_of_abs_le (hV.comp (measurable_const.prodMk measurable_id)) (hVb w)
      simp_rw [mul_assoc, integral_const_mul]
      congr 1
      calc
        _ = ∫ x, P[V w | F q] x * r x ∂P :=
          integral_congr_ae ((hw.1 q).mono fun x hx => by rw [hx])
        _ = _ := integral_condExp_mul_eq P F q hvw hr hrb
    _ = ∫ x, G x * R x ∂P := (integral_family_mul hVi hR hRb).symm
    _ = ∫ x, P[G | F q] x * r x ∂P := (integral_condExp_mul_eq P F q hG hr hrb).symm
    _ = _ := (htest _).symm

end Projection

public theorem rankCoefficientExpansionForwardHaarPartition_of_deps :
    DepartureProjectionJointTerminalVersionStatement →
    RankCoefficientExpansionForwardHaarPartitionStatement := by
  intro _
  refine ⟨rankCoefficientHaarWeights, ?_⟩
  intro D band Ω _ P _ F V W B hV hVb hW u h _ q
  have : IsFiniteMeasure (freeRanks D.s) :=
    isFiniteMeasure_restrict.mpr (measure_Ioo_lt_top (μ := volume)).ne
  exact condExp_weighted_integral (freeRanks D.s) P F (measurable_rankBasis D band u h)
    (abs_rankBasis_le D band u h) hV hVb hW q

end SKUpper
