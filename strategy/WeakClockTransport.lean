module
public import WeakClockMass

@[expose] public section

open Set MeasureTheory Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp.WeakClock
noncomputable section

set_option maxHeartbeats 800000
variable {D : Trial} {p q : Level}

open scoped NNReal

theorem anti (h : WeakClock D) :
    AntilipschitzWith (scalarSpeed D / fieldSpeed D.β D.ρ).toNNReal
      (fun q : Level => (varianceMap D q:ℝ)) := by
  have hf := field_pos h.1
  have hs := h.2.2.1
  have he (p q : Level) (hpq : p≤q) :
      dist p q ≤ (scalarSpeed D / fieldSpeed D.β D.ρ)*dist (varianceMap D p:ℝ) (varianceMap D q:ℝ) := by
    rcases hpq.eq_or_lt with rfl|hlt
    · simp
    rw [dist_comm, dist_comm (varianceMap D p:ℝ),Subtype.dist_eq,Real.dist_eq,Real.dist_eq,
      abs_of_pos (sub_pos.mpr (show (p:ℝ)<q from hlt)),
      abs_of_pos (sub_pos.mpr (show (varianceMap D p:ℝ)<varianceMap D q from h.monotone hlt))]
    rw [div_mul_eq_mul_div,le_div_iff₀ hf]
    have hx := h.2.2.2.2.2.2.2.1 p q hlt
    rw [div_mul_eq_mul_div] at hx
    linarith only [(div_le_iff₀ hs).mp hx]
  apply AntilipschitzWith.of_le_mul_dist
  intro p q
  rw [Real.coe_toNNReal _ (div_pos hs hf).le]
  rcases le_total p q with hl|hr
  · exact he _ _ hl
  rw [dist_comm,dist_comm (varianceMap D p:ℝ)]
  exact he _ _ hr

theorem density (h : WeakClock D) (C : ℝ≥0)
    (hb : Measure.map Subtype.val (freeMeasure D) ≤ (C : ℝ≥0∞) • (volume : Measure ℝ)) :
    Measure.map Subtype.val (imageFreeMeasure D) ≤
      ENNReal.ofReal ((C:ℝ)*(scalarSpeed D / fieldSpeed D.β D.ρ)) • (volume : Measure ℝ) := by
  refine Measure.le_iff.mpr (fun s hs => ?_)
  let E := (fun q : Level => (varianceMap D q:ℝ)) ⁻¹' s
  let r := scalarSpeed D / fieldSpeed D.β D.ρ
  have hm := h.continuous.measurable
  have hE : MeasurableSet E := (measurable_subtype_coe.comp hm) hs
  have hi := (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hE
  have h₁ := hb (Subtype.val '' E)
  rw [Measure.map_apply measurable_subtype_coe hi,Set.preimage_image_eq _ Subtype.val_injective,
    Measure.smul_apply,smul_eq_mul] at h₁
  have h₂ : volume (Subtype.val '' E) ≤ ENNReal.ofReal r * volume s := by
    have ht := h.anti.hausdorffMeasure_preimage_le zero_le_one s
    rw [ENNReal.rpow_one,hausdorffMeasure_real] at ht
    rw [←hausdorffMeasure_real,isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real]
    exact ht
  rw [Measure.map_apply measurable_subtype_coe hs,imageFreeMeasure,Measure.map_apply hm (measurable_subtype_coe hs),
    Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul C.coe_nonneg,ENNReal.ofReal_coe_nnreal,mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ zero_le)

theorem continuous_cdf (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hp : μ∈scalarFloor s)
    (ha : ∀ q, parisiFreeMeasure μ s {q} = 0) :
    Continuous (fun q : Level => Paper.parisiCDF μ q) := by
  have he : (fun q : Level => Paper.parisiCDF μ q) =
      fun q => (parisiFreeMeasure μ s).real (Iic q)+s :=
    funext fun q => (eq_sub_iff_add_eq.mp (parisiFreeMeasure_real_cdf μ s _ hs hp q.property)).symm
  rw [he]
  exact (free_cdf_continuous ha).add continuous_const

theorem transport (h : WeakClock D) (ha : ∀ q, freeMeasure D {q}=0) :
    VarianceClockMassTransport D := by
  have hs : D.s∈Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  exact ⟨h.push,h.floor,h.free,continuous_cdf _ _ hs D.profile.property ha,
    continuous_cdf _ _ hs h.floor (by rw [←h.free]; exact h.atomless ha),h.atomless ha,h.density⟩

end
end SKSharp.WeakClock
