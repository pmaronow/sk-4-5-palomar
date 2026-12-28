module
public import SX.Expand.Statements.PhysicalProduct

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.Sites UpperFlank

set_option maxHeartbeats 480000 in
theorem expPhysVersion_of_parts (labels : ExpPhysLabelsStatement)
    (weight : ExpPhysSideWeightStatement) (sum : ExpPhysSideSumStatement) :
    ExpPhysVersionStatement := by
  intro D ht j
  constructor
  · unfold expPhysVersion expPhysWeight
    refine Finset.measurable_sum _ fun v _ => Measurable.mul ?_
      ((measurable_pi_apply (expPhysFill D v)).comp measurable_fst.snd)
    refine Finset.measurable_prod _ fun i _ => ?_
    have hi : Measurable (fun z : (JointTimes j × JointTest j D.N) × Sample D =>
        (z.1.1.1 i,z.2)) :=
      ((measurable_pi_apply i).comp measurable_fst.fst.fst).prodMk measurable_snd
    have hσ (σ : Configuration D.N) :
        Measurable (fun z : (JointTimes j × JointTest j D.N) × Sample D =>
          jointSpinWeight D (z.1.1.1 i) z.2 σ) := by
      have hh := ((UpperFlank.jointSpinVersion D ht).1 σ).comp hi
      simpa only [Function.comp_def] using hh
    exact (hσ (v i).1).mul (hσ (v i).2)
  · intro x G hG ω
    refine (sum D j x G hG ω).trans ?_
    unfold expPhysVersion
    exact Finset.sum_congr rfl fun v _ =>
      congrArg (· * G (expPhysFill D v)) (weight D j x (labels j x) v ω)

end
end SKSharp
