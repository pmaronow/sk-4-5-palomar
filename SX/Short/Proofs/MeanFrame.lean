module
public import SX.Short.Statements.MeanRest

namespace SKSharp.Short.Proofs

open MeasureTheory Set

private theorem jointTree_chart {p} :
    SKSharp.jointTree (SKSharp.Mean.chart p) =
      SKSharp.Scalar.scalarPairTree (Sum.inl ((none, false) : SKSharp.JointName 0))
        (Sum.inl ((none, true) : SKSharp.JointName 0)) p := by
  have hb : SKSharp.jointPast (SKSharp.Mean.chart p).1 = [] := by
    simp [SKSharp.jointPast]
  unfold SKSharp.jointTree
  rw [hb]
  rfl

public theorem MeanFrame : SKSharp.Mean.FrameStatement := by
  intro s n x f p hp hS hm
  obtain ⟨ho, hocc, hlab, -⟩ := hS
  rw [jointTree_chart] at ho hocc hlab
  unfold SKSharp.Mean.frame
  refine
    { meas := fun _ => measurable_const
      diff := fun _ => by simp
      support := ?_
      moment := ?_
      diagram := ?_ }
  · rw [ae_dirac_eq, Filter.eventually_pure]
    exact fun _ => hp.2
  · rw [ae_dirac_eq, Filter.eventually_pure]
    exact fun _ => hm
  · rw [ae_dirac_eq, Filter.eventually_pure]
    rw [jointTree_chart]
    refine ⟨hlab, ho, hocc, ?_, ?_, ?_⟩
    · simp [SKSharp.Scalar.scalarPairTree, SKSharp.Heat.CompactTree.twig,
        SKSharp.Heat.CompactTree.size, SKSharp.Heat.CompactForest.size]
    · intro q hq
      simp [SKSharp.Scalar.scalarPairTree, SKSharp.Heat.CompactTree.twig,
        SKSharp.Heat.CompactTree.forkNodes, SKSharp.Heat.CompactTree.forestForkNodes] at hq
      exact ⟨(), hq.symm⟩
    · intro j
      refine ⟨?_, ?_⟩
      · simp [SKSharp.Scalar.scalarPairTree, SKSharp.Heat.CompactTree.twig,
          SKSharp.Heat.CompactTree.shareLeaf, SKSharp.Heat.CompactTree.shareLeafForest]
      · simp [SKSharp.Scalar.scalarPairTree, SKSharp.Heat.CompactTree.twig,
          SKSharp.Heat.CompactTree.sharedLevel, SKSharp.Heat.CompactTree.sharedLevelForest,
          SKSharp.Heat.CompactTree.labels]

end SKSharp.Short.Proofs
