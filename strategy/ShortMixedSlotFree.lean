module
public import ShortMixedSlotGate
public import HeatCompactBound

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat.Placement
noncomputable section

variable {ν : Measure ClockLevel} [IsFiniteMeasure ν]

set_option maxHeartbeats 1050000

theorem measureReal_Iic_continuous (hν : ∀ p,ν {p}=0) :
    Continuous (fun q : ClockLevel => ν.real (Iic q)) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let f (r : ClockLevel) := (Iic r).indicator (fun _ : ClockLevel => (1:ℝ))
  have he (r : ClockLevel) : ν.real (Iic r)=∫ z,f r z ∂ν := by
    rw [show f r = (Iic r).indicator (fun _ : ClockLevel => (1:ℝ)) from rfl,integral_indicator measurableSet_Iic,
      integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  change Tendsto (fun r : ClockLevel => ν.real (Iic r)) (𝓝 q) (𝓝 (ν.real (Iic q)))
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (.of_forall fun r => (measurable_const.indicator (measurableSet_Iic (a := r))).aestronglyMeasurable)
    (.of_forall fun r => .of_forall fun z => by
      change ‖f r z‖≤1
      unfold f
      by_cases hz : z∈Iic r <;> simp [hz]) (integrable_const _)
  filter_upwards [ae_time_ne hν q] with z hz
  rcases lt_or_gt_of_ne hz with hz|hz
  · have h : ∀ᶠ r : ClockLevel in 𝓝 q, z<r := IsOpen.mem_nhds isOpen_Ioi hz
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with r hr
    simp [f,hr.le,hz.le]
  · have h : ∀ᶠ r : ClockLevel in 𝓝 q, r<z := IsOpen.mem_nhds isOpen_Iio hz
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with r hr
    simp [f,not_le_of_gt hr,not_le_of_gt hz]

omit [IsFiniteMeasure ν] in
theorem measureReal_Iio_eq_Iic (hν : ∀ p,ν {p}=0) (q : ClockLevel) :
    ν.real (Iio q)=ν.real (Iic q) := by
  have e : Iic q=Iio q∪{q} := by
    ext r
    simp [le_iff_lt_or_eq]
  have h : ν (Iio q∪{q})=ν (Iio q) := le_antisymm
    ((measure_union_le _ _).trans_eq (by rw [hν q,add_zero])) (measure_mono subset_union_left)
  exact congrArg ENNReal.toReal ((congrArg ν e).trans h).symm

theorem ofFree_continuous (s : ℝ) (hν : ∀ p,ν {p}=0) :
    Continuous (CompactWeights.ofFree s ν).left ∧ Continuous (CompactWeights.ofFree s ν).right := by
  have hr : Continuous (fun q : ClockLevel => s+ν.real (Iic q)) := continuous_const.add (measureReal_Iic_continuous hν)
  exact ⟨by simpa only [CompactWeights.ofFree,measureReal_Iio_eq_Iic hν] using hr,hr⟩

end
end SKSharp.Heat.Placement
