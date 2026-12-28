module
public import SX.EarlyLong.Statements.Cubic
public import SitesMovingRow
public import HeatMomentExpansion
public import UNearMaskReceipts
public import KCompactScalar
public import KEarlierGeometry

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory

private theorem jointPast_empty (p : SKUpper.Level) :
    SKSharp.jointPast (SKSharp.EL.emptyTimes p).1 = [] := by
  simp [SKSharp.jointPast, SKSharp.EL.emptyTimes]

private theorem jointTree_empty (p : SKUpper.Level) :
    SKSharp.jointTree (SKSharp.EL.emptyTimes p) =
      SKSharp.Scalar.scalarPairTree (Sum.inl ((none, false) : SKSharp.JointName 0))
        (Sum.inl ((none, true) : SKSharp.JointName 0)) p := by
  unfold SKSharp.jointTree
  rw [jointPast_empty]
  rfl

private theorem jointTree_labels (p : SKUpper.Level) :
    (SKSharp.jointTree (SKSharp.EL.emptyTimes p)).labels =
      (SKSharp.Heat.Sites.emptyNames (SKSharp.JointName 0)).val := by
  rw [jointTree_empty, SKSharp.Scalar.scalarPairTree_labels]
  simp only [SKSharp.Heat.Sites.emptyNames, SKSharp.Heat.MarkedNames.active, Finset.map_empty,
    Finset.union_empty, Finset.map_val]
  have he : (Finset.univ : Finset (SKSharp.JointName 0)).val =
      (none, false) ::ₘ (none, true) ::ₘ 0 := by decide
  rw [he]
  simp

private theorem jointTree_orderedForks (p : SKUpper.Level) :
    (SKSharp.jointTree (SKSharp.EL.emptyTimes p)).orderedForks := by
  rw [jointTree_empty]
  simp [SKSharp.Scalar.scalarPairTree, SKSharp.Heat.CompactTree.orderedForks,
    SKSharp.Heat.CompactTree.orderedForest, SKSharp.Heat.CompactTree.twig]

private theorem jointTree_forkNodes (p : SKUpper.Level) :
    (SKSharp.jointTree (SKSharp.EL.emptyTimes p)).forkNodes = {p} := by
  rw [jointTree_empty]
  simp [SKSharp.Scalar.scalarPairTree, SKSharp.Heat.CompactTree.forkNodes,
    SKSharp.Heat.CompactTree.forestForkNodes, SKSharp.Heat.CompactTree.twig]

private theorem jointTree_occupied (p : SKUpper.Level) :
    (SKSharp.jointTree (SKSharp.EL.emptyTimes p)).occupied := by
  rw [jointTree_empty]
  simp [SKSharp.Scalar.scalarPairTree, SKSharp.Heat.CompactTree.occupied,
    SKSharp.Heat.CompactForest.occupied, SKSharp.Heat.CompactForest.length,
    SKSharp.Heat.CompactTree.twig]

private theorem pairCost_integrable (s : SKSharp.EL.Site) :
    Integrable (s.Q.pairCost s.D.profile.val 4) (SKUpper.freeMeasure s.D) := by
  have hν : IsFiniteMeasure (SKUpper.freeMeasure s.D) := by
    unfold SKUpper.freeMeasure; infer_instance
  exact Integrable.of_bound (s.Q.pairCost_continuous _ _).measurable.aestronglyMeasurable
    (s.Q.scalarRate ^ 4) (.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (s.Q.pairCost_nonneg _ _ _)]
      exact s.Q.pairCost_le _ _ _)

private theorem rest_bound (s : SKSharp.EL.Site) (p : SKUpper.Level)
    (hp : SKUpper.prescribedOriginal s.D p) :
    |s.rest p| ≤ SKSharp.EL.cubeTaylorCost s p := by
  have hν : ∀ q, SKUpper.freeMeasure s.D {q} = 0 := fun q =>
    SKSharp.actualFree_atomless s.clock s.transport q
  have hT := jointTree_labels p
  have hs : ∀ q ∈ (SKSharp.jointTree (SKSharp.EL.emptyTimes p)).forkNodes,
      q ∈ SKUpper.freeSupport s.D := by
    intro q hq
    rw [jointTree_forkNodes, Finset.mem_singleton] at hq
    rw [hq]
    exact hp.2
  have h1 := SKSharp.Heat.Sites.product_row s.D s.hm s.time
    (SKSharp.WeakClock.of_upper s.clock) s.size hν
    ((none, false) : SKSharp.JointName 0) ((none, true) : SKSharp.JointName 0)
    (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun _ => rfl) (fun _ _ => rfl)
    (SKSharp.jointTree (SKSharp.EL.emptyTimes p)) hT (jointTree_orderedForks p) hs
    SKSharp.EL.pool 3 (by simp [SKSharp.EL.pool])
  have hL := jointTree_occupied p
  have h2 := SKSharp.Heat.CompactRow.trialMomentExpansion s.D s.hm s.size s.time
    (SKSharp.WeakClock.of_upper s.clock) hν (fun _ => (1:ℝ))
    (SKSharp.Heat.Sites.pair ((none, false) : SKSharp.JointName 0) (none, true))
    (C := 1) (by norm_num) (fun _ => by simp)
    (fun w => (SKSharp.Heat.Sites.pair_abs _ _ w).le)
    (SKSharp.jointTree (SKSharp.EL.emptyTimes p)) hT (jointTree_orderedForks p) hL
    SKSharp.EL.pool 3 (by simp [SKSharp.EL.pool])
  dsimp only at h1 h2
  exact h1.trans (add_le_add h2 le_rfl)

public theorem CubicTaylor : SKSharp.EL.CubicTaylorStatement := by
  intro s p hp
  exact ⟨pairCost_integrable s, rest_bound s p hp⟩

end SKSharp.EarlyLong.Proofs
