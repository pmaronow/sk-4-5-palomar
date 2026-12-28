module
public import SX.Long.Statements.Fresh

namespace SKSharp.Long.Proofs

noncomputable section

open MeasureTheory Set SKUpper SKSharp.UpperFlank

private abbrev leaf05Line (μ : Paper.ParisiMeasure) : Measure ℝ :=
  (μ : Measure Paper.Overlap).map Subtype.val

private theorem leaf05_prob (μ : Paper.ParisiMeasure) : IsProbabilityMeasure (leaf05Line μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

private theorem leaf05_cdf_eq (μ : Paper.ParisiMeasure) :
    Paper.parisiCDF μ = ⇑(ProbabilityTheory.cdf (leaf05Line μ)) :=
  funext (FRSB.parisiCDF_eq_realCDF μ)

private theorem leaf05_point_zero (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc (0:ℝ) 1) (hμ : μ ∈ QuantitativePaper.scalarFloor s)
    (hfree : ∀ q : Paper.Overlap, QuantitativeFollowup.parisiFreeMeasure μ s {q} = 0)
    (z : Paper.Overlap) (hz : (z : ℝ) ≠ 0) :
    (μ : Measure Paper.Overlap) {z} = 0 := by
  have hne : QuantitativePaper.zeroOverlap ∉ ({z} : Set Paper.Overlap) := by
    intro h
    apply hz
    have h2 := mem_singleton_iff.mp h
    subst h2
    rfl
  rw [← QuantitativeFollowup.root_add_parisiFreeMeasure μ s hs hμ, Measure.add_apply,
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem hne, smul_zero, zero_add]
  exact hfree z

private theorem leaf05_line_atom (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc (0:ℝ) 1) (hμ : μ ∈ QuantitativePaper.scalarFloor s)
    (hfree : ∀ q : Paper.Overlap, QuantitativeFollowup.parisiFreeMeasure μ s {q} = 0)
    (x : ℝ) (hx : 0 < x) (hx1 : x ∈ Icc (0:ℝ) 1) :
    leaf05Line μ {x} = 0 := by
  rw [leaf05Line, Measure.map_apply measurable_subtype_coe (measurableSet_singleton x)]
  have hpre : (Subtype.val : Paper.Overlap → ℝ) ⁻¹' {x} = {(⟨x, hx1⟩ : Paper.Overlap)} := by
    ext q
    simp [Subtype.ext_iff]
  rw [hpre]
  exact leaf05_point_zero μ s hs hμ hfree _ hx.ne'

private theorem leaf05_leftLim (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc (0:ℝ) 1) (hμ : μ ∈ QuantitativePaper.scalarFloor s)
    (hfree : ∀ q : Paper.Overlap, QuantitativeFollowup.parisiFreeMeasure μ s {q} = 0)
    (x : ℝ) (hx : 0 < x) (hx1 : x ∈ Icc (0:ℝ) 1) :
    Function.leftLim ⇑(ProbabilityTheory.cdf (leaf05Line μ)) x =
      ⇑(ProbabilityTheory.cdf (leaf05Line μ)) x := by
  have := leaf05_prob μ
  have hm := (ProbabilityTheory.cdf (leaf05Line μ)).measure_singleton x
  rw [ProbabilityTheory.measure_cdf, leaf05_line_atom μ s hs hμ hfree x hx hx1] at hm
  have h0 := ENNReal.ofReal_eq_zero.mp hm.symm
  exact le_antisymm ((ProbabilityTheory.cdf (leaf05Line μ)).mono.leftLim_le le_rfl)
    (sub_nonpos.mp h0)

private theorem leaf05_contAt (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc (0:ℝ) 1) (hμ : μ ∈ QuantitativePaper.scalarFloor s)
    (hfree : ∀ q : Paper.Overlap, QuantitativeFollowup.parisiFreeMeasure μ s {q} = 0)
    (x : ℝ) (hx : 0 < x) (hx1 : x ∈ Icc (0:ℝ) 1) :
    ContinuousAt (Paper.parisiCDF μ) x := by
  have := leaf05_prob μ
  rw [leaf05_cdf_eq μ, continuousAt_iff_continuous_left_right]
  have hL := leaf05_leftLim μ s hs hμ hfree x hx hx1
  exact ⟨continuousWithinAt_Iio_iff_Iic.mp
      ((ProbabilityTheory.cdf (leaf05Line μ)).mono.continuousWithinAt_Iio_iff_leftLim_eq.mpr hL),
    (ProbabilityTheory.cdf (leaf05Line μ)).right_continuous x⟩

private theorem leaf05_right (μ : Paper.ParisiMeasure) (x : ℝ) :
    ContinuousWithinAt (Paper.parisiCDF μ) (Ici x) x := by
  have := leaf05_prob μ
  rw [leaf05_cdf_eq μ]
  exact (ProbabilityTheory.cdf (leaf05Line μ)).right_continuous x

private theorem leaf05_cdf_contOn (D : Trial) (hatom : ∀ q : Level, freeMeasure D {q} = 0) :
    ContinuousOn (SKUpper.cdf D) (Icc (0:ℝ) 1) := by
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · refine (leaf05_right D.profile.val x).mono ?_
    intro y hy
    change x ≤ y
    linarith [hy.1]
  · exact (leaf05_contAt D.profile.val D.s hs D.profile.property hatom x h hx).continuousWithinAt

public theorem Rank : SKSharp.Long.RankStatement := by
  unfold SKSharp.Long.RankStatement SKSharp.Long.Ranks
  intro D hatom
  have hzero : SKUpper.cdf D 0 = D.s := freeCDF_zero D (hatom 0)
  have hcont : ContinuousOn (SKUpper.cdf D) (Icc (0:ℝ) 1) := leaf05_cdf_contOn D hatom
  exact ⟨hzero, hcont, fullFreeRank_push D hzero hcont,
    freeQuantile_fullFreeRank_ae D hzero hcont, fun q => fullFreeRank_unit D hzero q⟩

end

end SKSharp.Long.Proofs
