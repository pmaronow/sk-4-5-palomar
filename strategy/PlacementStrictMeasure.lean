module
public import HeatCubicAssignment

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

theorem measurableSet_strict_zero (T : CompactTree X) :
    MeasurableSet {σ : Times | StrictAt 0 (T.retimeClocks σ)} := by
  cases T with
  | leaf M => simp only [CompactTree.retimeClocks,strict_leaf,Set.ofPred_true,MeasurableSet.univ]
  | fork p cs =>
    simp only [CompactTree.retimeClocks,strict_fork,Set.ofPred_and]
    exact (measurableSet_lt measurable_const (measurable_pi_apply p)).inter
      (measurableSet_orderedForest p cs)

theorem Draw.coeff_measurable {w : CompactWeights} (hL : Measurable w.left) (hR : Measurable w.right)
    (d : Draw) : Measurable (fun σ => d.coeff w σ) := by
  cases d with
  | stay | birth => exact measurable_const
  | join p k =>
    exact (hL.comp (measurable_pi_apply p)).sub (measurable_const.mul (hR.comp (measurable_pi_apply p)))

theorem Route.multiplier_meas {w : CompactWeights} (hL : Measurable w.left) (hR : Measurable w.right)
    (R : Route X) : Measurable (R.multiplier w) := by
  unfold multiplier
  induction R.draws with
  | nil => exact measurable_const
  | cons d _ ih => exact (d.coeff_measurable hL hR).mul ih

end
end SKSharp.Heat.Placement
