module
public import SKUpper.Statements.I.HardTrialGeometry

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

theorem constantParents_below_band_rank (D : Trial) (μ : Profile D.s) (j : ℕ)
    (hfloor : 0 < D.s) (hwidth : 0 < endpointWidth D.N) :
    occupiedConstantParents D μ j ⊆
      {i : ℕ | (i : ℝ) < 2 * bandValue D.s j / endpointWidth D.N} := by
  classical
  intro i hi
  change constantParent (atProfile D μ) i ∧
    0 < rankImage D (blockInterior D.N D.s i) (cdfBand D j) at hi
  have hbandReal : MeasurableSet {x : ℝ | bandValue D.s j ≤ 1 ∧
      bandValue D.s j ≤ Paper.parisiCDF D.profile.val x ∧
      (Paper.parisiCDF D.profile.val x < 2 * bandValue D.s j ∨
        (1 < 2 * bandValue D.s j ∧ Paper.parisiCDF D.profile.val x = 1))} := by
    have hcdfR := Paper.parisiCDF_measurable D.profile.val
    have hlow : MeasurableSet {x : ℝ | bandValue D.s j ≤ Paper.parisiCDF D.profile.val x} :=
      measurableSet_le (measurable_const : Measurable fun _ : ℝ => bandValue D.s j) hcdfR
    have hlt : MeasurableSet {x : ℝ | Paper.parisiCDF D.profile.val x < 2 * bandValue D.s j} :=
      measurableSet_lt hcdfR (measurable_const : Measurable fun _ : ℝ => 2 * bandValue D.s j)
    have heq : MeasurableSet {x : ℝ | Paper.parisiCDF D.profile.val x = 1} :=
      measurableSet_eq_fun hcdfR (measurable_const : Measurable fun _ : ℝ => (1 : ℝ))
    have hcase : MeasurableSet {x : ℝ | 1 < 2 * bandValue D.s j ∧
        Paper.parisiCDF D.profile.val x = 1} := by
      by_cases hc : 1 < 2 * bandValue D.s j
      · simpa [hc] using heq
      · simp [hc]
    by_cases hv : bandValue D.s j ≤ 1
    · have hm : MeasurableSet
          ({x : ℝ | bandValue D.s j ≤ Paper.parisiCDF D.profile.val x} ∩
            ({x : ℝ | Paper.parisiCDF D.profile.val x < 2 * bandValue D.s j} ∪
              {x : ℝ | 1 < 2 * bandValue D.s j ∧ Paper.parisiCDF D.profile.val x = 1})) :=
        hlow.inter (hlt.union hcase)
      have heq : {x : ℝ | bandValue D.s j ≤ 1 ∧
          bandValue D.s j ≤ Paper.parisiCDF D.profile.val x ∧
          (Paper.parisiCDF D.profile.val x < 2 * bandValue D.s j ∨
            (1 < 2 * bandValue D.s j ∧ Paper.parisiCDF D.profile.val x = 1))} =
          {x : ℝ | bandValue D.s j ≤ Paper.parisiCDF D.profile.val x} ∩
            ({x : ℝ | Paper.parisiCDF D.profile.val x < 2 * bandValue D.s j} ∪
              {x : ℝ | 1 < 2 * bandValue D.s j ∧ Paper.parisiCDF D.profile.val x = 1}) := by
        ext x
        simp [hv]
      exact hm.congr heq.symm
    · have heq : {x : ℝ | bandValue D.s j ≤ 1 ∧
          bandValue D.s j ≤ Paper.parisiCDF D.profile.val x ∧
          (Paper.parisiCDF D.profile.val x < 2 * bandValue D.s j ∨
            (1 < 2 * bandValue D.s j ∧ Paper.parisiCDF D.profile.val x = 1))} =
          (∅ : Set ℝ) := by
        ext x
        simp [hv]
      rw [heq]
      exact MeasurableSet.empty
  have hband : MeasurableSet (cdfBand D j) := by
    simpa [cdfBand, cdf] using
      hbandReal.preimage measurable_subtype_coe
  have hfq : Measurable (freeQuantile D) := by
    simpa [freeQuantile] using
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
  have hpre : MeasurableSet ((freeQuantile D) ⁻¹' cdfBand D j) := hfq hband
  have hpos := hi.2
  rw [rankImage, Measure.map_apply hfq hband] at hpos
  have hnonempty :
      (blockInterior D.N D.s i ∩ (freeQuantile D) ⁻¹' cdfBand D j).Nonempty := by
    by_contra hn
    have hempty : blockInterior D.N D.s i ∩ (freeQuantile D) ⁻¹' cdfBand D j = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hn
    have hempty' : (freeQuantile D) ⁻¹' cdfBand D j ∩ blockInterior D.N D.s i = ∅ := by
      simpa [Set.inter_comm] using hempty
    have hz : (freeRanks D.s).restrict (blockInterior D.N D.s i)
        ((freeQuantile D) ⁻¹' cdfBand D j) = 0 := by
      rw [Measure.restrict_apply hpre, hempty']
      simp [freeRanks]
    exact (ne_of_gt hpos) hz
  obtain ⟨w, hw⟩ := hnonempty
  have hwBlock : w ∈ blockInterior D.N D.s i := hw.1
  have hqBand : freeQuantile D w ∈ cdfBand D j := hw.2
  have hwDomain : w ∈ Ioo 0 (1 - D.s) := by
    rcases hwBlock with ⟨hl, hu⟩
    constructor
    · have hleft : 0 ≤ blockLeft D.N i := by
        unfold blockLeft
        exact mul_nonneg (Nat.cast_nonneg i) hwidth.le
      exact lt_of_le_of_lt hleft hl
    · exact lt_of_lt_of_le hu (min_le_left _ _)
  have hs : D.s ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact le_of_lt D.floorRange.1
    · linarith [D.floorRange.2]
  have hcum := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative
    D.profile.val D.s hs hwDomain
  have hcum' : D.s + w ≤ cdf D (freeQuantile D w) := by
    simpa [cdf, freeQuantile] using hcum
  change bandValue D.s j ≤ 1 ∧ bandValue D.s j ≤ cdf D (freeQuantile D w) ∧
    (cdf D (freeQuantile D w) < 2 * bandValue D.s j ∨
      (1 < 2 * bandValue D.s j ∧ cdf D (freeQuantile D w) = 1)) at hqBand
  have htop : cdf D (freeQuantile D w) < 2 * bandValue D.s j := by
    rcases hqBand.2.2 with h | ⟨h, he⟩
    · exact h
    · rw [he]
      exact h
  have hwupper : w < 2 * bandValue D.s j := by
    linarith
  have hleftw : (i : ℝ) * endpointWidth D.N < w := by
    simpa [blockLeft] using hwBlock.1
  change (i : ℝ) < 2 * bandValue D.s j / endpointWidth D.N
  rw [lt_div_iff₀ hwidth]
  nlinarith

theorem constantParents_count_bound (D : Trial) (μ : Profile D.s) (j : ℕ)
    (hfloor : 0 < D.s) (hwidth : 0 < endpointWidth D.N) :
    (occupiedConstantParents D μ j).Finite ∧
      ((occupiedConstantParents D μ j).ncard : ℝ) ≤
        3 + 2 * bandValue D.s j / endpointWidth D.N := by
  classical
  let x : ℝ := 2 * bandValue D.s j / endpointWidth D.N
  let n : ℕ := ⌊x⌋₊ + 2
  have hv : 0 < bandValue D.s j := by
    unfold bandValue
    positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hltFloor : x < (n : ℝ) := by
    dsimp [n]
    exact (Nat.lt_floor_add_one x).trans (by norm_num)
  have hsub : occupiedConstantParents D μ j ⊆ {i : ℕ | i < n} := by
    intro i hi
    have hix := constantParents_below_band_rank D μ j hfloor hwidth hi
    exact Nat.cast_lt.mp (hix.trans hltFloor)
  have hfinite : (occupiedConstantParents D μ j).Finite :=
    (Set.finite_Iio n).subset hsub
  refine ⟨hfinite, ?_⟩
  have hcard : (occupiedConstantParents D μ j).ncard ≤ n := by
    calc
      (occupiedConstantParents D μ j).ncard ≤ ({i : ℕ | i < n}).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_Iio n)
      _ = n := Set.ncard_Iio_nat n
  have hn : (n : ℝ) ≤ x + 2 := by
    dsimp [n, x]
    have hf := Nat.floor_le (show 0 ≤ 2 * bandValue D.s j / endpointWidth D.N by positivity)
    simpa [add_comm] using add_le_add_right hf (2 : ℝ)
  calc
    ((occupiedConstantParents D μ j).ncard : ℝ) ≤ n := by exact_mod_cast hcard
    _ ≤ x + 2 := hn
    _ ≤ 3 + x := by linarith

end SKUpper

public theorem SKUpper.W.K_4_2_3_6219538875bc.main :
    SKUpper.HardTrialConstantBandCountStatement := by
  intro D K μ hβ hwindow htrial j
  have hfloor : 0 < D.s := D.floorRange.1
  have hwidth : 0 < SKUpper.endpointWidth D.N := by
    unfold SKUpper.endpointWidth
    exact Real.rpow_pos_of_pos (by exact_mod_cast D.positiveSize) _
  exact SKUpper.constantParents_count_bound D μ j hfloor hwidth
