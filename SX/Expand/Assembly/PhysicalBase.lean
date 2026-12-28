module
public import SX.Expand.Statements.PhysicalBase

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.CompactRow Scalar Thermal

theorem expPhysPair_of_marginal (h : ExpPhysNamedMarginalStatement) : ExpPhysPairStatement := by
  intro D m hm hN ht hc hν X T ho hd x y hxy hx hy hs
  exact (h D m hm hN ht hc hν X T ho hd x y hxy hx hy hs
    (fun z => overlap D.N z.1 z.2)).trans
      (TwoCopy.integral_replicaOverlap_eq_mean D.positiveSize D.profile.val D.β (oldTime D) D.s
        D.positiveBeta.ne' (by unfold oldTime; linarith only [ht.1]) _)

theorem expPhysMean_of_pair (h : ExpPhysPairStatement) : MeanSeedStatement := by
  intro D ht hN hc mass q _hq
  let x : Name (Fin 2) := .inl 0
  let y : Name (Fin 2) := .inl 1
  have hxy : x ≠ y := by simp [x,y]
  let T := scalarPairTree x y q
  have ho : T.orderedForks := by
    simp [T, scalarPairTree, CompactTree.twig, CompactTree.orderedForks, CompactTree.orderedForest]
  have hd : T.labels.Nodup := by simp [T, scalarPairTree_labels, hxy]
  have hx : x ∈ T.labels := by simp [T, scalarPairTree_labels]
  have hy : y ∈ T.labels := by simp [T, scalarPairTree_labels]
  obtain ⟨hs,hl⟩ := scalarPairTree_pair_geometry q x y hxy
  have hp := h D (D.N-1) (by omega) (by omega) ht hc
    (trialFree_atomless D (trialVarianceClock_properties D hc).2.1 mass) _ T ho hd x y hxy hx hy hs
  exact hp.trans (congrArg (expectedSelfOverlap D) hl)

theorem expPhysBase_of_parts (names : ExpPhysLabelsStatement)
    (marginal : ExpPhysNamedMarginalStatement) : ExpPhysBaseStatement :=
  let pair := expPhysPair_of_marginal marginal
  ⟨names, pair, expPhysMean_of_pair pair⟩

end
end SKSharp
