module
public import SX.Move.Statements.Orders
public import KPlacementRectangleWeight

public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar

theorem moveAugmentTest : MoveAugmentTestStatement := by
  intro D P G a b hG p e H z z' hz
  have hH : H z = H z' := hG _ _ fun o ha hb =>
    hz _ (e.injective.ne ha) (e.injective.ne hb)
  have hr (s : Bool) : z (.inr s) = z' (.inr s) :=
    hz _ (fun h => by cases h) (fun h => by cases h)
  unfold augmentedMixedTest
  rw [hH, hr, hr]

theorem moveGateReverse : MoveGateReverseStatement := by
  intro D ht n Q P _ G a b T p i l
  unfold combGateResponse gatedProductRun
  rw [show ({i,l} : Cavity.Labels) = {l,i} by ext k; simp [or_comm]]
  congr 1
  funext U
  simp only [clockGateProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [mul_comm (clockGateFactor _ _ _)]

theorem moveSingleOrder_of_parts (hs : SplitIntegralStatement)
    (hl : MoveAugmentLabelsStatement) (hw : MoveAugmentWindowStatement)
    (hj : MoveAugmentTestStatement) : MoveSingleOrderStatement := by
  intro D n hn hN ht hc mass P _ G a b hab hG B p hp T hB hT R _hR i l hil Q e H J B' V Z
  have hFull : ∀ q, (V q).labels = (active ∅).val := hl P a b B p hT
  obtain ⟨hm, hmax, q, hpq, hq, ho⟩ := hw P a b B p hp hB
  have hZ : Tendsto (jointSecond D ht.1 Q J (e a) (e b) B' i l) (𝓝[>] p) (𝓝 Z) :=
    (hs D n hn hN ht hc mass (P ⊕ Bool) J (e a) (e b) (e.injective.ne hab)
      (hj D P G a b hG p) B' p q hm hmax hpq hq ho (hFull q) i l hil).1
  let C := ∑ z : P → Configuration D.N, ‖G z‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBound (z : P → Configuration D.N) : ‖G z‖ ≤ C :=
    Finset.single_le_sum (f := fun w => ‖G w‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ z)
  have hν := trialFree_atomless D (CompactRow.trialVarianceClock_properties D hc).2.1 mass
  have hnew (s : Bool) : Sum.inr s ∉ Set.range e := by
    rintro ⟨x, hx⟩
    cases hx
  obtain ⟨K, hK, hL, hComp⟩ := mixedComparison_of_injection D hn hN ht hc hν G hC hBound R e
    a b hab (.inr false) (.inr true) (hnew false) (hnew true) i l hil B p hp hB hT (hFull p)
  let L := linearResponseSecondRight D ht.1 J (e a) (e b) i l K p
  have he : Q.alpha/2 * L = Z := by
    let _ : (𝓝[>] p).NeBot := nhdsWithin_Ioi_neBot' ⟨1, hp⟩ le_rfl
    apply tendsto_nhds_unique _ hZ
    apply ((tendsto_const_nhds (x := Q.alpha/2)).mul hL).congr'
    filter_upwards with r
    rw [hK]
    rfl
  refine ⟨K, hK, hZ, he, ?_⟩
  have hscale : Q.alpha^2/(4*scalarSpeed D) * L = blend D/2 * Z := by
    have hα : Q.alpha = incidentVariance D := CompactRow.ofTrial_alpha D hn hN ht hc
    rw [← he, blend, ← hα]
    ring
  exact hComp.trans (congrArg (· + Q.alpha^2/8 * jointMixedError D ht.1 G a b B p R i l K) hscale)

theorem mixedOrders_of_single (hu : MoveSingleOrderStatement)
    (hr : MoveGateReverseStatement) : MixedOrdersStatement := by
  intro D n hn hN ht hc mass P _ G a b hab hG B p hp T hB hT R hR i l hil Q e H J B' V Z
  have h := hu D n hn hN ht hc mass P G a b hab hG B p hp hB hT R hR
  obtain ⟨K, hK, hZ, _, hs⟩ := h i l hil
  obtain ⟨K', hK', hZ', _, hs'⟩ := h l i hil.symm
  refine ⟨K, K', fun q => ⟨hK q, hK' q⟩, hZ, hZ', ?_⟩
  rw [hr D ht.1 n Q P G a b T p i l, mul_add, hs, hs']
  ring

theorem mixedOrders_of_parts (hs : SplitIntegralStatement)
    (ho : MoveOrdersPartsStatement) : MixedOrdersStatement :=
  mixedOrders_of_single (moveSingleOrder_of_parts hs ho.1 ho.2 moveAugmentTest) moveGateReverse

end
end SKSharp
