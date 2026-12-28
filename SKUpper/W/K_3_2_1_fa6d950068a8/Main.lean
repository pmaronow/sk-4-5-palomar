module
public import SKUpper.Statements.I.PenalizedAttainmentContactParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace SKUpper

private theorem cdf_tendsto_profile (s : ℝ) (μ : Profile s) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (hzero : (μ.val : Measure Paper.Overlap) {q | (q : ℝ) = x} = 0) :
    Tendsto (fun ν : Profile s => Paper.parisiCDF ν.val x) (𝓝 μ)
      (𝓝 (Paper.parisiCDF μ.val x)) := by
  let r : Paper.Overlap := ⟨x, ⟨hx.1.le, hx.2.le⟩⟩
  let E : Set Paper.Overlap := {q | (q : ℝ) ≤ x}
  have hE : E = Set.Iic r := by
    ext q
    change (q : ℝ) ≤ x ↔ (q : ℝ) ≤ x
    rfl
  have hsingle : (μ.val : Measure Paper.Overlap) {r} = 0 := by
    have heq : ({q : Paper.Overlap | (q : ℝ) = x}) = ({r} : Set Paper.Overlap) := by
      ext q
      change (q : ℝ) = x ↔ q = r
      constructor
      · intro h
        exact Subtype.ext h
      · intro h
        exact congrArg Subtype.val h
    rw [← heq]
    exact hzero
  have hfront : (μ.val : Measure Paper.Overlap) (frontier E) = 0 := by
    rw [hE]
    apply measure_mono_null (frontier_Iic_subset r)
    exact hsingle
  let m : Paper.ParisiMeasure := μ.val
  have hfront' : (m : Measure Paper.Overlap) (frontier E) = 0 := by
    change (μ.val : Measure Paper.Overlap) (frontier E) = 0
    exact hfront
  have hval : Tendsto (fun ν : Profile s => (ν.val : Measure Paper.Overlap) E)
      (𝓝 μ) (𝓝 ((m : Measure Paper.Overlap) E)) := by
    apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (μs_lim := continuous_subtype_val.tendsto μ) hfront'
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (m : Measure Paper.Overlap) E)).comp hval
  change Tendsto (fun ν : Profile s => ENNReal.toReal ((ν.val : Measure Paper.Overlap) E))
    (𝓝 μ) (𝓝 (ENNReal.toReal ((m : Measure Paper.Overlap) E))) at hreal
  change Tendsto (fun ν : Profile s =>
    ((ν.val : Measure Paper.Overlap) {q | (q : ℝ) ≤ x}).toReal)
    (𝓝 μ) (𝓝 (Paper.parisiCDF μ.val x))
  simpa [Paper.parisiCDF, E, m] using hreal

private theorem freeQuantile_le_iff_cdf (s : ℝ) (μ : Paper.ParisiMeasure)
    (hs : s ∈ Icc (0 : ℝ) 1) {w x : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) (1 - s)) (hx : x ∈ Icc (0 : ℝ) 1) :
    (QuantitativeFollowup.parisiFreeQuantile μ s w : ℝ) ≤ x ↔
      w ≤ Paper.parisiCDF μ x - s := by
  have hlevel : s + w ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hs.1, hw.1, hw.2]
  change QuantitativeFollowup.parisiQuantile μ (s + w) ≤ x ↔ _
  rw [QuantitativeFollowup.parisiQuantile_le_iff μ (s + w) x hx]
  rw [QuantitativeFollowup.quantileLevel_eq hlevel]
  constructor <;> intro h <;> linarith

private theorem profile_freeQuantile_tendsto (D : Trial) (μ : Profile D.s) {w : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) (1 - D.s))
    (hcont : ContinuousAt
      (fun z : ℝ => (QuantitativeFollowup.parisiFreeQuantile μ.val D.s z : ℝ)) w) :
    Tendsto (fun ν : Profile D.s =>
      (QuantitativeFollowup.parisiFreeQuantile ν.val D.s w : ℝ)) (𝓝 μ)
      (𝓝 (QuantitativeFollowup.parisiFreeQuantile μ.val D.s w : ℝ)) := by
  let atoms : Set ℝ := {x | 0 < (μ.val : Measure Paper.Overlap) {q | (q : ℝ) = x}}
  have hatoms : atoms.Countable := by
    dsimp [atoms]
    exact Measure.countable_meas_level_set_pos (μ := (μ.val : Measure Paper.Overlap))
      (g := fun q : Paper.Overlap => (q : ℝ)) (by fun_prop)
  have hs : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · filter_upwards with ν
      have hnonneg : 0 ≤ (QuantitativeFollowup.parisiFreeQuantile ν.val D.s w : ℝ) :=
        (QuantitativeFollowup.parisiFreeQuantile ν.val D.s w).property.1
      exact ha0.trans_le hnonneg
    · have ha' : 0 ≤ a := le_of_not_gt ha0
      have hq01 : (QuantitativeFollowup.parisiFreeQuantile μ.val D.s w : ℝ) ∈ Icc (0 : ℝ) 1 :=
        (QuantitativeFollowup.parisiFreeQuantile μ.val D.s w).property
      have hqa : a < (QuantitativeFollowup.parisiFreeQuantile μ.val D.s w : ℝ) := ha
      obtain ⟨x, hxNot, hxI⟩ :=
        (hatoms.dense_compl ℝ).exists_mem_open isOpen_Ioo
          (nonempty_Ioo.mpr hqa)
      have hx0 : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha' hxI.1, hxI.2.trans_le hq01.2⟩
      have hxzero : (μ.val : Measure Paper.Overlap) {q | (q : ℝ) = x} = 0 := by
        have hnot : ¬ 0 < (μ.val : Measure Paper.Overlap) {q | (q : ℝ) = x} :=
          fun h => hxNot h
        exact le_antisymm (le_of_not_gt hnot) bot_le
      have hcdf := cdf_tendsto_profile D.s μ hx0 hxzero
      have hiff : ¬ w ≤ Paper.parisiCDF μ.val x - D.s := by
        intro h
        have hle := (freeQuantile_le_iff_cdf D.s μ.val hs hw
          ⟨hx0.1.le, hx0.2.le⟩).2 h
        exact (not_le_of_gt hxI.2) hle
      have hstrict : Paper.parisiCDF μ.val x - D.s < w := lt_of_not_ge hiff
      have hfree := hcdf.sub_const D.s
      filter_upwards [hfree.eventually (isOpen_Iio.mem_nhds hstrict)] with ν hν
      have hiffν := freeQuantile_le_iff_cdf D.s ν.val hs hw
        ⟨hx0.1.le, hx0.2.le⟩
      have hnot : ¬ (QuantitativeFollowup.parisiFreeQuantile ν.val D.s w : ℝ) ≤ x := by
        intro hle
        have : w ≤ Paper.parisiCDF ν.val x - D.s := hiffν.mp hle
        exact (not_le_of_gt hν) this
      exact lt_trans hxI.1 (lt_of_not_ge hnot)
  · intro b hb
    have hq01 : (QuantitativeFollowup.parisiFreeQuantile μ.val D.s w : ℝ) ∈ Icc (0 : ℝ) 1 :=
      (QuantitativeFollowup.parisiFreeQuantile μ.val D.s w).property
    by_cases hb1 : 1 < b
    · filter_upwards with ν
      have hle : (QuantitativeFollowup.parisiFreeQuantile ν.val D.s w : ℝ) ≤ 1 :=
        (QuantitativeFollowup.parisiFreeQuantile ν.val D.s w).property.2
      exact hle.trans_lt hb1
    · have hb' : b ≤ 1 := le_of_not_gt hb1
      obtain ⟨y, hyNot, hyI⟩ :=
        (hatoms.dense_compl ℝ).exists_mem_open isOpen_Ioo
          (nonempty_Ioo.mpr hb)
      have hy0 : y ∈ Ioo (0 : ℝ) 1 := ⟨hq01.1.trans_lt hyI.1, hyI.2.trans_le hb'⟩
      have hyzero : (μ.val : Measure Paper.Overlap) {q | (q : ℝ) = y} = 0 := by
        have hnot : ¬ 0 < (μ.val : Measure Paper.Overlap) {q | (q : ℝ) = y} :=
          fun h => hyNot h
        exact le_antisymm (le_of_not_gt hnot) bot_le
      have hqmono : Monotone
          (fun z : ℝ => (QuantitativeFollowup.parisiFreeQuantile μ.val D.s z : ℝ)) := by
        intro z z' hzz'
        exact QuantitativeFollowup.parisiFreeQuantile_monotone μ.val D.s hzz'
      have hQnear : ∀ᶠ z in 𝓝[>] w,
          z ∈ Ioo (0 : ℝ) (1 - D.s) ∧ w < z ∧
            (QuantitativeFollowup.parisiFreeQuantile μ.val D.s z : ℝ) < y := by
        filter_upwards
          [Filter.Eventually.filter_mono nhdsWithin_le_nhds
              (hcont.eventually (isOpen_Iio.mem_nhds hyI.1)),
            Filter.Eventually.filter_mono nhdsWithin_le_nhds
              (isOpen_Ioo.mem_nhds hw),
            self_mem_nhdsWithin] with z hz hdom hgt
        exact ⟨hdom, hgt, hz⟩
      obtain ⟨z, hz⟩ := hQnear.exists
      have hzDom : z ∈ Ioo (0 : ℝ) (1 - D.s) := hz.1
      have hzgt : w < z := hz.2.1
      have hzlt : (QuantitativeFollowup.parisiFreeQuantile μ.val D.s z : ℝ) < y := hz.2.2
      have hcumulative := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative
        μ.val D.s hs hzDom
      have hcdfmono := Paper.parisiCDF_monotone μ.val
      have hwy : w < Paper.parisiCDF μ.val y - D.s := by
        have hle : z ≤ Paper.parisiCDF μ.val y - D.s := by
          have hle' : D.s + z ≤ Paper.parisiCDF μ.val y := by
            exact hcumulative.trans (hcdfmono (le_of_lt hzlt))
          linarith
        exact lt_of_lt_of_le hzgt hle
      have hcdf := cdf_tendsto_profile D.s μ hy0 hyzero
      have hfree := hcdf.sub_const D.s
      filter_upwards [hfree.eventually (isOpen_Ioi.mem_nhds hwy)] with ν hν
      have hiffν := freeQuantile_le_iff_cdf D.s ν.val hs hw
        ⟨hy0.1.le, hy0.2.le⟩
      have hle : (QuantitativeFollowup.parisiFreeQuantile ν.val D.s w : ℝ) ≤ y :=
        hiffν.mpr (le_of_lt hν)
      exact hle.trans_lt hyI.2

theorem penalizedAttainmentContactRankPenaltyContinuity_of_deps :
    PenalizedAttainmentContactRankPenaltyContinuityStatement := by
  intro D C hC
  let Q : Profile D.s → ℝ → ℝ := fun ν w =>
    (QuantitativeFollowup.parisiFreeQuantile ν.val D.s w : ℝ)
  let F : Profile D.s → ℝ → ℝ := fun ν w => (Q ν w - C w) ^ 2
  change Continuous (fun ν : Profile D.s => ∫ w, F ν w ∂freeRanks D.s)
  apply continuous_iff_continuousAt.mpr
  intro μ
  change Tendsto (fun ν : Profile D.s => ∫ w, F ν w ∂freeRanks D.s) (𝓝 μ)
    (𝓝 (∫ w, F μ w ∂freeRanks D.s))
  have hfinite : IsFiniteMeasure (freeRanks D.s) := by
    constructor
    rw [freeRanks, Measure.restrict_apply_univ]
    simp [Real.volume_Ioo]
  have hQmeas (ν : Profile D.s) : Measurable (Q ν) := by
    dsimp [Q]
    exact continuous_subtype_val.measurable.comp
      (QuantitativeFollowup.parisiFreeQuantile_measurable ν.val D.s)
  have hFmeas (ν : Profile D.s) : AEStronglyMeasurable (F ν) (freeRanks D.s) := by
    have hm : Measurable (fun w : ℝ => Q ν w - C w) := (hQmeas ν).sub hC.1
    change AEStronglyMeasurable (fun w : ℝ => (Q ν w - C w) ^ 2) (freeRanks D.s)
    exact hm.pow_const 2 |>.aestronglyMeasurable
  have hbound : ∀ᶠ ν in 𝓝 μ, ∀ᵐ w ∂freeRanks D.s, ‖F ν w‖ ≤ (1 : ℝ) := by
    filter_upwards [] with ν
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have hq : Q ν w ∈ Icc (0 : ℝ) 1 := by
      change (QuantitativeFollowup.parisiFreeQuantile ν.val D.s w : ℝ) ∈ Icc (0 : ℝ) 1
      exact (QuantitativeFollowup.parisiFreeQuantile ν.val D.s w).property
    have hc : C w ∈ Icc (0 : ℝ) 1 := hC.2.2 w hw
    have hd : |Q ν w - C w| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hq.1, hq.2, hc.1, hc.2]
    change ‖(Q ν w - C w) ^ 2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases abs_le.mp hd with ⟨hd₁, hd₂⟩
    nlinarith
  have hQmono : Monotone (Q μ) := by
    intro x y hxy
    dsimp [Q]
    exact QuantitativeFollowup.parisiFreeQuantile_monotone μ.val D.s hxy
  have hbad : {w : ℝ | ¬ ContinuousAt (Q μ) w}.Countable :=
    hQmono.countable_not_continuousAt
  have hgood0 : ∀ᵐ w ∂volume, ContinuousAt (Q μ) w := by
    simpa using hbad.ae_notMem volume
  have hgood : ∀ᵐ w ∂freeRanks D.s, ContinuousAt (Q μ) w :=
    ae_restrict_of_ae hgood0
  have hlim : ∀ᵐ w ∂freeRanks D.s,
      Tendsto (fun ν : Profile D.s => F ν w) (𝓝 μ) (𝓝 (F μ w)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hgood] with w hw hcont
    have hq := profile_freeQuantile_tendsto D μ hw hcont
    have hcomp : ContinuousAt (fun q : ℝ => (q - C w) ^ 2) (Q μ w) := by
      fun_prop
    change Tendsto (fun ν : Profile D.s => (Q ν w - C w) ^ 2)
      (𝓝 μ) (𝓝 ((Q μ w - C w) ^ 2))
    exact hcomp.tendsto.comp hq
  have hboundInt : Integrable (fun _ : ℝ => (1 : ℝ)) (freeRanks D.s) :=
    (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).2 hfinite
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ : ℝ => 1)
    (hF_meas := Filter.Eventually.of_forall hFmeas)
    hbound hboundInt hlim

end SKUpper
