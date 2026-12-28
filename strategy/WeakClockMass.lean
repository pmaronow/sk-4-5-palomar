module
public import WeakClockBuild

@[expose] public section

open Set MeasureTheory Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp.WeakClock
noncomputable section

set_option maxHeartbeats 800000
variable {D : Trial} {p q : Level}

theorem continuous (h : WeakClock D) : Continuous (varianceMap D) := by
  obtain ⟨e,he⟩ := h.2.2.2.1
  exact (funext he) ▸ e.continuous

theorem monotone (h : WeakClock D) : StrictMono (varianceMap D) := h.2.2.2.2.1

theorem push (h : WeakClock D) (q : Level) :
    imageCDF D (varianceMap D q) = cdf D q ∧
    imageFreeMeasure D (Iic (varianceMap D q)) = freeMeasure D (Iic q) ∧
    imageFreeMeasure D (Iio (varianceMap D q)) = freeMeasure D (Iio q) := by
  have h₁ : varianceMap D ⁻¹' Iic (varianceMap D q) = Iic q :=
    Set.ext fun _ => h.monotone.le_iff_le
  have h₂ : varianceMap D ⁻¹' Iio (varianceMap D q) = Iio q :=
    Set.ext fun _ => h.monotone.lt_iff_lt
  unfold imageFreeMeasure
  rw [Measure.map_apply h.continuous.measurable measurableSet_Iic,
    Measure.map_apply h.continuous.measurable measurableSet_Iio,h₁,h₂]
  refine ⟨?_,rfl,rfl⟩
  change ((D.profile.val:Measure Level).map (varianceMap D)).real (Iic (varianceMap D q)) =
    (D.profile.val:Measure Level).real (Iic q)
  rw [measureReal_def,Measure.map_apply h.continuous.measurable measurableSet_Iic,h₁]
  rfl

theorem floor (h : WeakClock D) : imageProfile D ∈ scalarFloor D.s := by
  have he := (h.push 0).1
  rw [h.2.2.2.2.2.1] at he
  rw [mem_scalarFloor_iff,zeroMass_eq_parisiCDF_zero]
  change D.s ≤ imageCDF D (↑(0:Level))
  rw [he]
  exact scalarFloor_cdf_lower D.profile.property (show (0:ℝ)≤0 from le_rfl)

theorem free (h : WeakClock D) :
    imageFreeMeasure D = parisiFreeMeasure (imageProfile D) D.s := by
  have hs : D.s∈Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hm := h.continuous.measurable
  have hz : varianceMap D zeroOverlap=zeroOverlap := h.2.2.2.2.2.1
  have he := congrArg (Measure.map (varianceMap D)) (root_add_parisiFreeMeasure D.profile.val D.s hs D.profile.property)
  rw [Measure.map_add _ _ hm,Measure.map_smul _ hm.aemeasurable,Measure.map_dirac' hm,hz] at he
  have eq := he.trans (root_add_parisiFreeMeasure (imageProfile D) D.s hs h.floor).symm
  ext A
  have hf : (ENNReal.ofReal D.s • Measure.dirac zeroOverlap) A ≠ ⊤ := by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  exact (ENNReal.add_right_inj hf).mp (congrArg (fun μ : Measure Level => μ A) eq)

theorem atomless (h : WeakClock D) (ha : ∀ q, freeMeasure D {q}=0) (q : Level) :
    imageFreeMeasure D {q}=0 := by
  obtain ⟨p,rfl⟩ := onto h.continuous h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 q
  rw [imageFreeMeasure,Measure.map_apply h.continuous.measurable (measurableSet_singleton _),
    show varianceMap D ⁻¹' {varianceMap D p} = {p} from Set.ext fun _ => h.monotone.injective.eq_iff]
  exact ha p

theorem free_cdf_continuous {ν : Measure Level} [IsFiniteMeasure ν] (ha : ∀ q, ν {q}=0) :
    Continuous (fun q => ν.real (Iic q)) := by
  simp_rw [←integral_indicator_one measurableSet_Iic]
  apply continuous_iff_continuousAt.mpr
  intro q
  apply continuousAt_of_dominated (bound := fun _ => (1:ℝ))
  · exact .of_forall fun _ => aestronglyMeasurable_const.indicator measurableSet_Iic
  · exact .of_forall fun p => .of_forall fun x => by
      by_cases hx : x≤p <;> simp [Set.indicator, hx]
  · exact integrable_const _
  have hq : ∀ᵐ r ∂ν, r≠q := ae_iff.mpr (by simpa using ha q)
  filter_upwards [hq] with r hr
  rcases hr.lt_or_gt with h|h
  · apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [Ioi_mem_nhds h] with p hp
    simp [Set.indicator,show r ≤ p from (show r<p from hp).le]
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [Iio_mem_nhds h] with p hp
  simp [Set.indicator,show ¬r≤p from (show p<r from hp).not_ge]

end
end SKSharp.WeakClock
