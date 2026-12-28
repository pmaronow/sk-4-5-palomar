module
public import SX.Short.Statements.PrimitiveExpansion

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.Cubic Cavity
open SKSharp.Primitive

mutual
  private theorem p10_retime_congr_tree {X : Type} (g g' : ClockLevel → ClockLevel)
      (T : CompactTree X) (h : ∀ q ∈ T.forkNodes, g q = g' q) :
      T.retimeClocks g = T.retimeClocks g' := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      have hq : g q = g' q := h q (by simp [CompactTree.forkNodes])
      have hc : cs.retimeClocks g = cs.retimeClocks g' :=
        p10_retime_congr_forest g g' cs (fun r hr => h r (by simp [CompactTree.forkNodes, hr]))
      simp only [CompactTree.retimeClocks, hq, hc]
  termination_by structural T

  private theorem p10_retime_congr_forest {X : Type} (g g' : ClockLevel → ClockLevel)
      (cs : CompactForest X) (h : ∀ q ∈ CompactTree.forestForkNodes cs, g q = g' q) :
      cs.retimeClocks g = cs.retimeClocks g' := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      have ht : ∀ q ∈ t.forkNodes, g q = g' q := fun q hq =>
        h q (by simp [CompactTree.forestForkNodes, hq])
      have hs : ∀ q ∈ CompactTree.forestForkNodes ts, g q = g' q := fun q hq =>
        h q (by simp [CompactTree.forestForkNodes, hq])
      simp only [CompactForest.retimeClocks, p10_retime_congr_tree g g' t ht,
        p10_retime_congr_forest g g' ts hs]
  termination_by structural cs
end

private theorem p10_abs_clip_le (b x : ℝ) (hb : 0 ≤ b) : |SKUpper.clip b x| ≤ b := by
  unfold SKUpper.clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem p10_continuous_clip (b : ℝ) : Continuous (SKUpper.clip b) := by
  unfold SKUpper.clip
  exact continuous_const.max (continuous_const.min continuous_id)

private theorem p10_pair_abs_le_one {O : Type} (a b : O) (w : O → Bool) :
    |pair a b w| ≤ 1 := by
  have h : ∀ s : Bool, |Paper.spinSign s| ≤ 1 := by
    intro s
    cases s <;> norm_num [Paper.spinSign]
  unfold pair
  rw [abs_mul]
  calc |Paper.spinSign (w a)| * |Paper.spinSign (w b)| ≤ 1 * 1 :=
        mul_le_mul (h _) (h _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem p10_feature_abs_le {β : ℝ} {r : Row β} (o : Order r) (z : JointName o.h → Bool) :
    |feature o z| ≤ 1 :=
  p10_pair_abs_le_one _ _ z

private theorem p10_literal_bound {β : ℝ} {r : Row β} (o : Order r) (x : oldTimes o) (G : test o)
    (hG : bounded o G) :
    ∀ V, ‖literal o x G V‖ ≤ |cumulantBound (marksA o) * (o.C * o.b ^ (marksA o).card)| := by
  intro V
  unfold literal
  split_ifs
  · exact (endpointCubicTest_bound r.D r.ht.1 r.Q (SKUpper.clip o.b) o.pos.le o.nonneg
      (fun y _ => p10_abs_clip_le o.b y o.pos.le) G hG (feature o) (p10_feature_abs_le o)
      (marksA o) V).trans (le_abs_self _)
  · rw [norm_zero]
    exact abs_nonneg _

private theorem p10_literal_measurable {β : ℝ} {r : Row β} (o : Order r) (x : oldTimes o)
    (G : test o) :
    TreeTestMeasurable (fun _ : Unit => literal o x G) := by
  intro t
  have := CompactShape.clockBorel t
  have hE := (endpointCubicTest_measurable (Z := Unit) r.D r.ht.1 r.Q (SKUpper.clip o.b)
    (p10_continuous_clip o.b).measurable (fun _ : Unit => G) (fun _ => measurable_const)
    (feature o) (p10_feature_abs_le o) (marksA o)) t
  have hsl (a b : Names o) :
      Measurable fun p : Unit × CompactShape.clocks t =>
        (CompactShape.realize t p.2).sharedLevel a b :=
    (CompactShape.continuous_sharedLevel a b t).measurable.comp measurable_snd
  have hS : MeasurableSet {p : Unit × CompactShape.clocks t |
      ∀ i ∈ marksA o, (CompactShape.realize t p.2).sharedLevel (mark i false) (mark i true)
        ∉ stamps o x} := by
    have hEq : {p : Unit × CompactShape.clocks t |
        ∀ i ∈ marksA o, (CompactShape.realize t p.2).sharedLevel (mark i false) (mark i true)
          ∉ stamps o x} =
        ⋂ i ∈ marksA o, (fun p : Unit × CompactShape.clocks t =>
          (CompactShape.realize t p.2).sharedLevel (mark i false) (mark i true)) ⁻¹'
            ((stamps o x).toFinset : Set ClockLevel)ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter₂, Set.mem_preimage, Set.mem_compl_iff,
        Finset.mem_coe, List.mem_toFinset]
    rw [hEq]
    exact Finset.measurableSet_biInter (marksA o) fun i _ => hsl _ _ (Finset.measurableSet _).compl
  show Measurable fun p : Unit × CompactShape.clocks t =>
    literal o x G (CompactShape.realize t p.2)
  unfold literal
  exact Measurable.ite hS hE measurable_const

private theorem p10_run_eq_masked {β : ℝ} {r : Row β} {o : Order r} (T : Template o)
    (x : oldTimes o) (G : test o) (hG : bounded o G) :
    (jointTree x).run r.w 0 (tags marks (marksA o)) (literal o x G) =
      (T.choices.map fun R => T.masked R x G).sum := by
  have hfin : IsFiniteMeasure (freeMeasure r.D) := by
    unfold freeMeasure
    infer_instance
  have : IsFiniteMeasure (CompactWeights.ofFree r.D.s (freeMeasure r.D)).free := hfin
  have hw := CompactWeights.ofFree_bounded r.D.s (freeMeasure r.D)
  have hL := CompactWeights.ofFree_left_measurable r.D.s (freeMeasure r.D)
  have hR := CompactWeights.ofFree_right_measurable r.D.s (freeMeasure r.D)

  have hret : (jointTree T.y).retimeClocks (T.lift x) =
      (jointTree T.y).retimeClocks (T.atTime x id) := by
    refine p10_retime_congr_tree _ _ _ fun q hq => ?_
    exact (SKSharp.Heat.Placement.panelAt_of_mem _ _ _ hq).symm

  have h01 : (0 : ClockLevel) ≠ 1 := zero_ne_one
  have h0 : (T.atTime x id) 0 = 0 := by
    show SKSharp.Heat.Placement.rootPanelAt 0 (jointTree T.y) (T.lift x) id 0 = 0
    rw [SKSharp.Heat.Placement.rootPanelAt]
    by_cases h : (0 : ClockLevel) ∈ (jointTree T.y).forkNodes
    · rw [SKSharp.Heat.Placement.panelAt_of_mem _ _ _ h]
      exact T.root x
    · rw [SKSharp.Heat.Placement.panelAt_of_nmem _ _ _ h, Function.update_of_ne h01,
        Function.update_self]
  have hrun := SKSharp.Heat.Placement.run_panels hw hL hR (p10_literal_measurable o x G)
    (abs_nonneg _) (p10_literal_bound o x G hG) T.unused (T.atTime x id)
  rw [h0] at hrun
  rw [← T.relabel x, ← T.tagsL, hret, hrun]
  congr 1
  apply List.map_congr_left
  intro R hR
  have hsl : ∀ q ∈ R.freeSlots, q ∉ insert 0 (jointTree T.y).forkNodes ∧ q ≠ 1 := fun q hq =>
    ⟨SKSharp.Heat.Placement.freeSlots_disjoint T.unused hR hq, by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((SKSharp.Heat.Placement.freeSlots_sub hR).subset hq)
      exact T.top z hz⟩
  have key := SKSharp.Heat.Placement.integrateSlots_rootPanelAt (freeMeasure r.D)
    (R.panel r.w (literal o x G)) 0 (jointTree T.y) R.freeSlots hsl (T.lift x) id
  exact key.symm

public theorem PrimitiveRawExpansion : SKSharp.Primitive.RawExpansionStatement := by
  intro β r o T hE
  unfold SKSharp.Primitive.RawExpansion
  intro x hx G hG
  rw [hE x hx G hG]
  congr 1
  exact p10_run_eq_masked T x G hG

end SKSharp.Short.Proofs
