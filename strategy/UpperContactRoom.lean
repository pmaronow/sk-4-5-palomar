module
public import UpperTailTop
public import UActualClock

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

theorem contact_room {D : Trial} {C : ℝ → ℝ} (hp : Penalized D C)
    {v h : ℝ} (hv : v+8*h ≤ 1) (hg : ∀ q : Level, expectedSelfOverlap D q ≤ v) :
    ∀ q ∈ freeSupport D, (q:ℝ)+4*h ≤ 1 := by
  let S := {q : Level | (q:ℝ)+4*h ≤ 1}
  have hS : IsClosed S := isClosed_le (continuous_subtype_val.add continuous_const) continuous_const
  have he : ∀ᵐ q ∂freeMeasure D, q ∈ S := by
    have hm : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
      parisiFreeQuantile_printed_open_map D.profile.val D.s
    have hmq := parisiFreeQuantile_measurable D.profile.val D.s
    rw [← hm]
    apply (ae_map_iff (f := freeQuantile D) (p := fun q => q ∈ S) hmq.aemeasurable hS.measurableSet).mpr
    filter_upwards [native.contact.2 D C hp,ae_restrict_mem measurableSet_Ioo] with w hw hw'
    have hC := (hp.2.1.2.2 w hw').2
    change canonicalFreeRank D w+4*h ≤ 1
    linarith only [hw,hC,hg (freeQuantile D w),hv]
  exact fun _ hq => Measure.support_subset_of_isClosed hS he hq

end
end SKSharp.Path
