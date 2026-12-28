module
public import SX.Move.Statements.Strict
public import ShortMixedRightRow
public import ShortMixedCombRight

namespace SKSharp.Move.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical
open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Heat.Sites

public theorem SecondBottom : SKSharp.MoveSecondBottomStatement := by
  intro D n hn hN ht hc mass P _ G a b hab B t ht1 T hStrict
  have hφ : StrictMono (varianceMap D) := (CompactRow.trialVarianceClock_properties D hc).2.1
  have hν : ∀ p, freeMeasure D {p} = 0 := fun p => trialFree_atomless D hφ mass p
  obtain ⟨M, hM⟩ := (Set.finite_range (fun z => ‖G z‖)).bddAbove
  have hG : ∀ z, ‖G z‖ ≤ max 0 M := fun z =>
    le_trans (hM (Set.mem_range_self z)) (le_max_right _ _)
  obtain ⟨K, hK, -⟩ := exists_comb_rightFrame (.inl a) (.inl b) B (marks 0 ++ marks 1)
  have hT' : ∀ᶠ r : ClockLevel in 𝓝[>] t, (K.treeAt r).orderedForks := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with r hr
    rw [hK r]
    exact (hStrict r hr).1.2
  have e1 : (K.treeAt 1).labels = K.tree.labels := CompactTree.retime_labels _ _
  have hL : K.tree.labels = (active ∅).val := by
    rw [← e1, hK 1]
    exact (hStrict 1 ht1).2
  have hlim := tendsto_linearResponseSecondRight D hn hN ht hc hν G (le_max_left 0 M) hG
    a b hab 0 1 (by norm_num) K t hT' hL
  show ∃ Z, Tendsto (jointSecond D ht.1 (CompactRow.ofTrial D hn ht hc) G a b B 0 1)
    (𝓝[>] t) (𝓝 Z)
  refine ⟨(CompactRow.ofTrial D hn ht hc).alpha/2 *
    linearResponseSecondRight D ht.1 G a b 0 1 K t, ?_⟩
  refine Tendsto.congr' ?_ (hlim.const_mul ((CompactRow.ofTrial D hn ht hc).alpha/2))
  refine Filter.Eventually.of_forall fun r => ?_
  simp only [jointSecond, hK]

end SKSharp.Move.Proofs
