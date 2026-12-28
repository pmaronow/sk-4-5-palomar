module
public import SX.Short.Statements.PrimitiveExpansion
public import HeatFarCover

namespace SKSharp.Short.Proofs

open MeasureTheory
open SKSharp.Heat.MarkedNames (mark)

private theorem clip_zero_pos {b : ℝ} (hb : 0 < b) : SKUpper.clip b 0 = 0 := by
  show max (-b) (min b 0) = 0
  rw [min_eq_right hb.le, max_eq_right (show -b ≤ (0:ℝ) by linarith)]

private theorem mark_mem_tags {O : Type} {A : SKSharp.Cavity.Labels} {j : ℕ} (hj : j ∈ A) (b : Bool) :
    mark (O := O) j b ∈ SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := O)) A := by
  unfold SKSharp.Cavity.tags
  refine List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr hj, ?_⟩
  cases b <;> simp [SKSharp.Heat.MarkedNames.marks, SKSharp.Heat.MarkedNames.mark]

private theorem joint_forks {j : ℕ} (x : SKSharp.JointTimes j) (q : SKSharp.Heat.ClockLevel) :
    q ∈ (SKSharp.jointTree x).forkNodes ↔ q ∈ List.ofFn x.1 ∨ q = x.2 := by
  unfold SKSharp.jointTree
  rw [SKSharp.Heat.Placement.comb_forks]
  unfold SKSharp.jointPast
  simp [List.map_ofFn, Function.comp_def]

private theorem stamp_lt_one {β : ℝ} {r : SKSharp.Primitive.Row β} {o : SKSharp.Primitive.Order r}
    (T : SKSharp.Primitive.Template o) {q : SKSharp.Heat.ClockLevel}
    (h : q ∈ List.ofFn T.y.1 ∨ q = T.y.2) : q < 1 := by
  have hm : q ∈ SKSharp.Primitive.stamps o T.y := by
    unfold SKSharp.Primitive.stamps
    rcases h with h | h
    · exact List.mem_append_left _ h
    · subst h
      exact List.mem_append_right _ (List.mem_singleton_self _)
  exact (T.good.2 q hm).2

private theorem atTime_one {β : ℝ} {r : SKSharp.Primitive.Row β} {o : SKSharp.Primitive.Order r}
    (T : SKSharp.Primitive.Template o) (x : SKSharp.Primitive.oldTimes o)
    (σ : SKSharp.Heat.Placement.Times) : T.atTime x σ 1 = 1 := by
  have h1 : (1 : SKSharp.Heat.ClockLevel) ∉ (SKSharp.jointTree T.y).forkNodes := by
    intro h
    exact lt_irrefl _ (stamp_lt_one T ((joint_forks T.y 1).mp h))
  exact SKSharp.Heat.Placement.panelAt_at_top (SKSharp.jointTree T.y) (T.lift x)
    (Function.update σ 0 0) h1

private theorem atTime_fork {β : ℝ} {r : SKSharp.Primitive.Row β} {o : SKSharp.Primitive.Order r}
    (T : SKSharp.Primitive.Template o) (x : SKSharp.Primitive.oldTimes o)
    (σ : SKSharp.Heat.Placement.Times) {p : SKSharp.Heat.ClockLevel}
    (hp : p ∈ (SKSharp.jointTree T.y).forkNodes) : T.atTime x σ p = T.lift x p :=
  SKSharp.Heat.Placement.panelAt_of_mem (SKSharp.jointTree T.y) (T.lift x)
    (Function.update σ 0 0) hp

private theorem atTime_free {β : ℝ} {r : SKSharp.Primitive.Row β} {o : SKSharp.Primitive.Order r}
    (T : SKSharp.Primitive.Template o) (x : SKSharp.Primitive.oldTimes o)
    (σ : SKSharp.Heat.Placement.Times) {R : SKSharp.Primitive.RouteOn o} (hR : R ∈ T.choices)
    {q : SKSharp.Heat.ClockLevel} (hq : q ∈ SKSharp.Heat.Placement.Route.freeSlots R) :
    T.atTime x σ q = σ q := by
  have hd := SKSharp.Heat.Placement.freeSlots_disjoint T.unused hR hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hd (Finset.mem_insert_self _ _)
  have hnf : q ∉ (SKSharp.jointTree T.y).forkNodes := fun h => hd (Finset.mem_insert_of_mem h)
  have hq1 : q ≠ 1 := by
    obtain ⟨z, hz, e⟩ := List.mem_map.mp ((SKSharp.Heat.Placement.freeSlots_sub hR).subset hq)
    intro h1
    exact T.top z hz (e.trans h1)
  exact (SKSharp.Heat.Placement.panelAt_at_free (SKSharp.jointTree T.y) (T.lift x)
    (Function.update σ 0 0) hnf hq1).trans (Function.update_of_ne hq0 ..)

private theorem lift_fork_mem {β : ℝ} {r : SKSharp.Primitive.Row β} {o : SKSharp.Primitive.Order r}
    (T : SKSharp.Primitive.Template o) (x : SKSharp.Primitive.oldTimes o)
    {p : SKSharp.Heat.ClockLevel} (hp : p ∈ (SKSharp.jointTree T.y).forkNodes) :
    T.lift x p ∈ SKSharp.Primitive.stamps o x := by
  have h1 : T.lift x p ∈
      (SKSharp.Heat.CompactTree.retimeClocks (T.lift x) (SKSharp.jointTree T.y)).forkNodes := by
    rw [SKSharp.Heat.Spine.fork_image]
    exact Finset.mem_image_of_mem _ hp
  rw [T.relabel x, joint_forks] at h1
  unfold SKSharp.Primitive.stamps
  rcases h1 with h | h
  · exact List.mem_append_left _ h
  · rw [h]
    exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem endpointProduct_zero {D : SKUpper.Trial} (ht : 0 < D.ρ) {φ : ℝ → ℝ} (hφ : φ 0 = 0)
    {O : Type} (G : (O → QuantitativePaper.Configuration D.N) → ℝ) (A : SKSharp.Cavity.Labels)
    (T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name O)) {i : ℕ} (hi : i ∈ A)
    (hs : SKSharp.Heat.CompactTree.shareLeaf (mark i false) (mark i true) T) :
    SKSharp.Heat.Sites.endpointProductMoment D ht φ G A T = 0 := by
  have hz : ∀ w : SKSharp.Heat.MarkedNames.Name O → QuantitativePaper.Configuration D.N,
      φ (SKSharp.Heat.Sites.markedFluctuation D i T w) = 0 := fun w => by
    unfold SKSharp.Heat.Sites.markedFluctuation
    simp only [hs, ↓reduceIte, hφ]
  have hp : ∀ w : SKSharp.Heat.MarkedNames.Name O → QuantitativePaper.Configuration D.N,
      ∏ j ∈ A, φ (SKSharp.Heat.Sites.markedFluctuation D j T w) = 0 := fun w =>
    Finset.prod_eq_zero hi (hz w)
  have h0 : ∀ σ, SKSharp.Heat.Sites.productEndpointFamily D φ G A
      (SKSharp.Heat.CompactShape.shapeOf T).fst (SKSharp.Heat.CompactShape.shapeOf T).snd σ = 0 := by
    intro σ
    unfold SKSharp.Heat.Sites.productEndpointFamily
    simp only [SKSharp.Heat.CompactShape.realize_shapeOf, hp, mul_zero]
  unfold SKSharp.Heat.Sites.endpointProductMoment SKSharp.Heat.endpointValue
  simp only [h0, integral_zero]

private theorem terminal_zero_of_shareLeaf {β : ℝ} {r : SKSharp.Primitive.Row β}
    (o : SKSharp.Primitive.Order r) (G : SKSharp.Primitive.test o)
    {U : SKSharp.Primitive.Tree o} {i : ℕ} (hi : i ∈ SKSharp.Primitive.marksA o)
    (hs : SKSharp.Heat.CompactTree.shareLeaf (mark i false) (mark i true) U) :
    SKSharp.Primitive.terminal o G U = 0 := by
  unfold SKSharp.Primitive.terminal SKSharp.Heat.Sites.endpointCubicTest
  rw [endpointProduct_zero r.ht.1 (clip_zero_pos o.pos) G _ U hi hs, mul_zero]

private theorem panel_literal_zero {β : ℝ} {r : SKSharp.Primitive.Row β}
    {o : SKSharp.Primitive.Order r} (T : SKSharp.Primitive.Template o)
    (x : SKSharp.Primitive.oldTimes o) (G : SKSharp.Primitive.test o)
    {R : SKSharp.Primitive.RouteOn o} (hR : R ∈ T.choices) {i : ℕ}
    (hi : i ∈ SKSharp.Primitive.marksA o)
    (hnf : SKSharp.Primitive.slot o R i ∉ SKSharp.Heat.Placement.Route.freeSlots R)
    (σ : SKSharp.Heat.Placement.Times) :
    SKSharp.Heat.Placement.Route.panel r.w (SKSharp.Primitive.literal o x G) R (T.atTime x σ) = 0 := by
  have hmem : ∀ j ∈ SKSharp.Primitive.marksA o, ∀ b : Bool, mark j b ∈ R.tree.labels := by
    intro j hj b
    rw [SKSharp.Heat.Placement.route_names hR]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (by
      rw [T.tagsL]
      exact mark_mem_tags hj b)))
  have hnd : R.tree.labels.Nodup := by
    rw [SKSharp.Heat.Placement.route_names hR]
    exact T.names
  have hlit : SKSharp.Primitive.literal o x G (R.tree.retimeClocks (T.atTime x σ)) = 0 := by
    by_cases hs : SKSharp.Heat.CompactTree.shareLeaf (mark i false) (mark i true) R.tree
    · have hs' := (SKSharp.Heat.CompactTree.retime_shareLeaf (T.atTime x σ) _ _ R.tree).mpr hs
      unfold SKSharp.Primitive.literal
      split_ifs
      all_goals first
        | exact terminal_zero_of_shareLeaf o G hi hs'
        | rfl
    · have hp := SKSharp.Heat.CompactTree.sharedLevel_mem hnd (hmem i hi false) (hmem i hi true) hs
      have hfork := ((SKSharp.Heat.Placement.route_has_slot hR _).mp hp).resolve_left hnf
      have hval : (R.tree.retimeClocks (T.atTime x σ)).sharedLevel (mark i false) (mark i true)
          = T.lift x (R.tree.sharedLevel (mark i false) (mark i true)) := by
        rw [SKSharp.Heat.CompactTree.retime_sharedLevel (T.atTime x σ) (atTime_one T x σ),
          atTime_fork T x σ hfork]
      unfold SKSharp.Primitive.literal
      split_ifs with hc
      all_goals first
        | exact absurd (by rw [hval]; exact lift_fork_mem T x hfork) (hc i hi)
        | rfl
  unfold SKSharp.Heat.Placement.Route.panel
  rw [hlit, mul_zero]

private theorem panel_literal_eq {β : ℝ} {r : SKSharp.Primitive.Row β}
    {o : SKSharp.Primitive.Order r} (T : SKSharp.Primitive.Template o)
    (x : SKSharp.Primitive.oldTimes o) (G : SKSharp.Primitive.test o)
    {R : SKSharp.Primitive.RouteOn o} (hR : R ∈ T.choices)
    (hA : SKSharp.Primitive.allFree o R) (σ : SKSharp.Heat.Placement.Times)
    (hσ : ∀ q ∈ SKSharp.Heat.Placement.Route.freeSlots R, σ q ∉ SKSharp.Primitive.stamps o x) :
    SKSharp.Heat.Placement.Route.panel r.w (SKSharp.Primitive.literal o x G) R (T.atTime x σ)
      = SKSharp.Heat.Placement.Route.panel r.w (SKSharp.Primitive.terminal o G) R (T.atTime x σ) := by
  have key : ∀ j ∈ SKSharp.Primitive.marksA o,
      (R.tree.retimeClocks (T.atTime x σ)).sharedLevel (mark j false) (mark j true)
        ∉ SKSharp.Primitive.stamps o x := by
    intro j hj
    have hfree : R.tree.sharedLevel (mark j false) (mark j true)
        ∈ SKSharp.Heat.Placement.Route.freeSlots R := hA j hj
    rw [SKSharp.Heat.CompactTree.retime_sharedLevel (T.atTime x σ) (atTime_one T x σ),
      atTime_free T x σ hR hfree]
    exact hσ _ hfree
  have hlit : SKSharp.Primitive.literal o x G (R.tree.retimeClocks (T.atTime x σ))
      = SKSharp.Primitive.terminal o G (R.tree.retimeClocks (T.atTime x σ)) := by
    unfold SKSharp.Primitive.literal
    exact ite_eq_left key
  unfold SKSharp.Heat.Placement.Route.panel
  rw [hlit]

public theorem PrimitiveRouteMask : SKSharp.Primitive.RouteMaskStatement := by
  intro β r o T R hR
  unfold SKSharp.Primitive.RouteMask
  intro x _ G _
  split_ifs with hA
  · have : MeasureTheory.NullSingletonClass (SKUpper.freeMeasure r.D) :=
      ⟨fun q => SKSharp.actualFree_atomless r.clock r.mass q⟩
    have hS : ({q | q ∈ SKSharp.Primitive.stamps o x} : Set SKSharp.Heat.ClockLevel).Countable :=
      (List.finite_toSet _).countable
    have hB : ∀ᵐ q ∂(SKUpper.freeMeasure r.D),
        q ∈ ({q | q ∉ SKSharp.Primitive.stamps o x} : Set SKSharp.Heat.ClockLevel) :=
      hS.ae_notMem _
    unfold SKSharp.Primitive.Template.masked SKSharp.Primitive.Template.integral
    apply SKSharp.Heat.Placement.integrateSlots_congr_good _ _ hB
    intro σ hσ
    exact panel_literal_eq T x G hR hA σ hσ
  · obtain ⟨i, hi, hnf⟩ : ∃ i ∈ SKSharp.Primitive.marksA o,
        SKSharp.Primitive.slot o R i ∉ SKSharp.Heat.Placement.Route.freeSlots R := by
      unfold SKSharp.Primitive.allFree at hA
      push Not at hA
      exact hA
    unfold SKSharp.Primitive.Template.masked
    simp only [panel_literal_zero T x G hR hi hnf]
    exact SKSharp.Heat.Placement.integrateSlots_zero _ _ _

end SKSharp.Short.Proofs
