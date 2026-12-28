module
public import SX.Short.Statements.OrderedCurrent
import ShortMixedJointFork
import ShortMixedResidualPayoff
import ShortMixedTrimAnchorPick
import ShortMixedAnchorPriceRead
import ShortMixedAnchorForkRead
import KSpineOutsideSupport

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical ENNReal

namespace SKSharp.Short.Proofs

noncomputable section

open Heat Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Placement Heat.Sites
open Scalar Cavity Multiset Thermal
open UpperFlank ShortOrderedData

private theorem rho_pos {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) : 0 < d.D.ρ := d.f.ht.1

private theorem width_nonneg {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) : 0 ≤ d.H :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (by linarith [d.x.one]) _)

private theorem mix_test_bound {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (m : Mix) (w : Label → Configuration d.D.N) : ‖d.Mtest m w‖ ≤ 2 * d.H := by
  rw [Real.norm_eq_abs]
  exact centeredPairClipAt_bound d.D (width_nonneg d) m.q _ _

private theorem mix_row_admissible {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (m : Mix) : Admissible (d.Mrow m) := by
  let G := d.Mtest m
  let A := if m.aug then augmentedMixedTest d.D G m.p (.inr false) (.inr true) else G
  let I : Labels := if m.aug then {m.i} else {m.i,m.j}
  have hH := width_nonneg d
  have hG : ∀ w, ‖G w‖ ≤ 2 * d.H := mix_test_bound d m
  have hA (w : Label → Configuration d.D.N) : ‖A w‖ ≤ 2*d.H*2 := by
    unfold A
    split
    · exact augmentedMixedTest_bound d.D G m.p _ _ (mul_nonneg (by norm_num) hH) hG w
    · exact (hG w).trans (by linarith)
  have h₁ := mixedRowCharge_admissible d.D d.f.hc (rho_pos d) A a b m.i m.j I
    (by positivity) hA
  have h₂ := mixedProjectedCharge_admissible d.D d.f.hc (rho_pos d) G m.p a b m.i m.j
    (projectedNames e chosen m.i) (mul_nonneg (by norm_num) hH) hG
  obtain ⟨C,hC,hbC⟩ := h₁.bdd
  obtain ⟨E,hE,hbE⟩ := h₂.bdd
  refine ⟨fun S => ?_, C+E, add_nonneg hC hE, fun U => ?_⟩
  · exact (h₁.meas S).sub (h₂.meas S)
  · exact (norm_sub_le _ _).trans (add_le_add (hbC U) (hbE U))

private theorem mix_slot_integrable {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (m : Mix) (R : Route (Name Label)) (hR : R ∈ m.panels) (σ : Times) :
    Integrable (fun t => d.charge m R (Function.update σ (m.slot R) t)) d.ν := by
  let _ : IsFiniteMeasure d.ν := parisiFreeMeasure_finite d.D.profile.val d.D.s
  have h := mix_row_admissible d m
  obtain ⟨C,hC,hB⟩ := h.bdd
  have hR' := Route.regular_panel (CompactWeights.ofFree_bounded d.D.s d.ν)
    (CompactWeights.ofFree_left_measurable d.D.s d.ν)
    (CompactWeights.ofFree_right_measurable d.D.s d.ν) h.scalar_treeMeasurable hC hB hR
  exact (hR'.integrable σ (m.slot R)).const_mul _

private abbrev N := Name Label
private abbrev Tree := CompactTree N
private abbrev Forest := CompactForest N
private abbrev sideLabel (b : Bool) : Label := .inl (some 0,b)
private abbrev side (b : Bool) : N := .inl (sideLabel b)
private abbrev extra (b : Bool) : N := .inl (.inr b)
private def current (m : Mix) (b : Bool) : N := if m.aug then extra b else mark m.j b
private def retained (m : Mix) : Finset N := {side false, side true, current m false, current m true}
private def observed (m : Mix) : Finset N := retained m ∪ {mark m.i false, mark m.i true}
private def clipNames : Finset Label := {sideLabel false,sideLabel true}

private theorem retained_cases {m : Mix} {x : N} (hx : x ∈ retained m) :
    (∃ b, x = side b) ∨ (∃ b, x = current m b) := by
  simp only [retained, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨false,rfl⟩
  · exact Or.inl ⟨true,rfl⟩
  · exact Or.inr ⟨false,rfl⟩
  · exact Or.inr ⟨true,rfl⟩

private theorem side_retained (m : Mix) (u : Bool) : side u ∈ retained m := by
  cases u <;> simp [retained]
private theorem current_retained (m : Mix) (u : Bool) : current m u ∈ retained m := by
  cases u <;> simp [retained]
private theorem retained_observed {m : Mix} {x : N} (hx : x ∈ retained m) : x ∈ observed m :=
  Finset.mem_union_left _ hx
private theorem side_observed (m : Mix) (u : Bool) : side u ∈ observed m :=
  Finset.mem_union_left _ (side_retained m u)
private theorem current_observed (m : Mix) (u : Bool) : current m u ∈ observed m :=
  Finset.mem_union_left _ (current_retained m u)
private theorem mark_observed (m : Mix) (u : Bool) : mark m.i u ∈ observed m := by
  cases u <;> simp [observed]

private theorem clip_ext {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (m : Mix)
    (f g : Label → Configuration d.D.N) (h : ∀ x ∈ clipNames, f x = g x) :
    d.Mtest m f = d.Mtest m g := by
  change centeredPairClipAt d.D d.H m.q (f (sideLabel false)) (f (sideLabel true)) =
    centeredPairClipAt d.D d.H m.q (g (sideLabel false)) (g (sideLabel true))
  rw [h _ (by simp [clipNames]), h _ (by simp [clipNames])]

private theorem chosen_pair : chosen = ({(some (0 : Fin 1),false),(some (0 : Fin 1),true)} :
    Finset (JointName 1)) := by
  ext ⟨i,b⟩
  cases i with
  | none => simp [chosen]
  | some i =>
    rw [show i = 0 from Subsingleton.elim _ _]
    cases b <;> simp [chosen]

private theorem projected_members (i : ℕ) (z : N) :
    z ∈ projectedNames e chosen i ↔ z = side false ∨ z = side true ∨ z = mark i false ∨ z = mark i true := by
  rw [chosen_pair, projectedNames]
  simp [e, jointInclusion, mixedOldLabel]
  tauto

private def chartNode (q : Level) (x y : N) (T : Tree) : Tree :=
  .fork q (.cons (twig x) (.cons (twig y) (.cons T .nil)))

private def chart (aug : Bool) (q p z : Level) : Tree :=
  chartNode q (side false) (side true)
    (if aug then chartNode p (extra false) (extra true) (scalarPairTree (.inl a) (.inl b) z)
     else scalarPairTree (.inl a) (.inl b) z)

private theorem frame_chart (m : Mix) (z : Level) : m.frame.treeAt z = chart m.aug m.q m.p z := by
  rw [m.eq]
  cases m.aug <;> rfl

private abbrev frameClocks (m : Mix) (z : Level) : Times := Function.update m.frame.clocks m.frame.vertex z
private theorem frame_top (m : Mix) (z : Level) : frameClocks m z 1 = 1 :=
  (Function.update_of_ne m.frame.top_ne z m.frame.clocks).trans m.frame.atTop
private theorem frame_entrance (m : Mix) (z : Level) : frameClocks m z m.frame.entrance = 0 :=
  (Function.update_of_ne m.frame.entrance_ne z m.frame.clocks).trans m.frame.atEntrance

private theorem local_levels {s : ShortScope} {n : ℕ} {d : ShortOrderedData s n}
    {k : ℕ} {q p : Level} (h : d.Local k q p) : 0 < q ∧ q < p ∧ p < 1 := by
  have h' : ([q,p] : List Level).Pairwise (· < ·) ∧
      ∀ z ∈ ([q,p] : List Level), z ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := h.strict
  exact ⟨(h'.2 q (by simp)).1.1, (List.pairwise_cons.mp h'.1).1 _ (by simp), (h'.2 p (by simp)).1.2⟩

mutual
  private theorem map_tree_clocks {X : Type} (σ : Times) (T : CompactTree X) :
      (T.retimeClocks σ).windowForks univ = (T.windowForks univ).map σ := by
    cases T with
    | leaf A => rfl
    | fork q P =>
      simp only [CompactTree.retimeClocks, windowForks, mem_univ, ite_true, Multiset.map_cons,
        map_forest_clocks σ P]
  termination_by structural T

  private theorem map_forest_clocks {X : Type} (σ : Times) (P : CompactForest X) :
      (P.retimeClocks σ).windowForks univ = (P.windowForks univ).map σ := by
    cases P with
    | nil => rfl
    | cons T P => simp only [CompactForest.retimeClocks, CompactForest.windowForks, Multiset.map_add,
        map_tree_clocks σ T, map_forest_clocks σ P]
  termination_by structural P
end

mutual
  private theorem below_symbol {X : Type} (σ : Times) (T : CompactTree X) (u : Level) (x : X) (P : Prop)
      (h : Below (σ u) x P (T.retimeClocks σ)) : Below u x P T := by
    cases T with
    | leaf A => trivial
    | fork q B =>
      refine ⟨fun he => ?_, below_forest_symbol σ B u x P h.2⟩
      have h' := h.1 (congrArg σ he)
      simpa only [CompactForest.retime_labels] using h'
  termination_by structural T

  private theorem below_forest_symbol {X : Type} (σ : Times) (B : CompactForest X) (u : Level) (x : X) (P : Prop)
      (h : BelowForest (σ u) x P (B.retimeClocks σ)) : BelowForest u x P B := by
    cases B with
    | nil => trivial
    | cons T B => exact ⟨below_symbol σ T u x P h.1, below_forest_symbol σ B u x P h.2⟩
  termination_by structural B
end

mutual
  private theorem forward_step {σ : Times} {x : N} {u a : Level} (T : Tree)
      {s : Step Tree} (hs : s ∈ steps x u a T)
      (ho : (T.retimeClocks σ).forward (σ a)) (ha : s.draw.Allows σ) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨ha.1.le, trivial, trivial, trivial⟩
    | fork p P =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨s, hs, rfl⟩ | rfl | rfl
      · exact ⟨ho.1, forward_steps P hs ho.2 ha⟩
      · exact ⟨ho.1, trivial, ho.2⟩
      · exact ⟨ha.1.le, ⟨ha.2.le, ho.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forward_steps {σ : Times} {x : N} {u a : Level} (P : Forest)
      {s : Step Forest} (hs : s ∈ forestSteps x u a P)
      (ho : (P.retimeClocks σ).forward (σ a)) (ha : s.draw.Allows σ) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases P with
    | nil => simp [forestSteps] at hs
    | cons T P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact ⟨forward_step T hs ho.1 ha, ho.2⟩
      · exact ⟨ho.1, forward_steps P hs ho.2 ha⟩
  termination_by structural P
end

private theorem forward_route {σ : Times} {a : Level} {xs : List (N × Level)} {T : Tree}
    {r : Route N} (hr : r ∈ routes a xs T) (ho : (T.retimeClocks σ).forward (σ a))
    (ha : r.allowed σ) : (r.tree.retimeClocks σ).forward (σ a) := by
  induction xs generalizing T r with
  | nil =>
    have he : r = ⟨[], T⟩ := by simpa only [routes, List.mem_singleton] using hr
    subst r
    exact ho
  | cons e es ih =>
    obtain ⟨x,u⟩ := e
    rw [routes] at hr
    obtain ⟨s,hs,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hr
    exact ih (r := r) hr' (forward_step T hs ho (ha _ List.mem_cons_self))
      (fun i hi => ha i (List.mem_cons_of_mem _ hi))

private theorem free_not_base (m : Mix) {R : Route N} (hR : R ∈ m.panels)
    {v : Level} (hv : v ∈ R.freeSlots) : v ≠ m.frame.entrance ∧
      v ∉ m.frame.tree.forkNodes ∧ v ≠ 1 := by
  have h := (freeSlots_sub hR).subset hv
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact ⟨(m.frame.unused.2 z hz).1,(m.frame.unused.2 z hz).2,
    fun he => m.frame.top_preserved (he ▸ h)⟩

private theorem frozen_clock (m : Mix) {R : Route N}
    (hv : m.slot R ∈ R.freeSlots) {σ : Times} (hσ : m.fixed R σ) (t : Level) (u : Level)
    (hu : u ∉ R.freeSlots) : Function.update σ (m.slot R) t u = m.start u := by
  have hn : u ≠ m.slot R := fun he => hu (by rwa [he])
  rw [Function.update_of_ne hn, hσ _ hu]

private theorem frozen_forward (m : Mix) {R : Route N} (hR : R ∈ m.panels)
    (hv : m.slot R ∈ R.freeSlots) {σ : Times} (hσ : m.fixed R σ) (t : Level)
    (hqp : m.q ≤ m.p) (h : R.allowed (Function.update σ (m.slot R) t)) :
    (R.tree.retimeClocks (Function.update σ (m.slot R) t)).forward 0 := by
  let τ := Function.update σ (m.slot R) t
  have he : τ m.frame.entrance = 0 := (frozen_clock m hv hσ t _
    (fun h => (free_not_base m hR h).1 rfl)).trans (frame_entrance m m.p)
  have hb : m.frame.tree.retimeClocks τ = m.frame.treeAt m.p :=
    m.frame.tree.retime_congr_forkNodes _ _ (fun u hu =>
      frozen_clock m hv hσ t u (fun h => (free_not_base m hR h).2.1 hu))
  have hf : (m.frame.tree.retimeClocks τ).forward (τ m.frame.entrance) := by
    rw [he,hb,frame_chart]
    cases m.aug <;> simp [chart, chartNode, scalarPairTree, twig, CompactTree.forward,
      shapeOf, forestShapeOf, clockOrdered, forestClockOrdered, hqp]
  have h' := forward_route hR hf h
  rwa [he] at h'

mutual
  private theorem step_old_level {x y z : N} {u a : Level} {T : Tree} {s : Step Tree}
      (hs : s ∈ steps z u a T) (hx : x ∈ T.labels) (hy : y ∈ T.labels) (hzx : x ≠ z) (hzy : y ≠ z) :
      s.result.sharedLevel x y = T.sharedLevel x y := by
    cases T with
    | leaf A =>
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl
      · rfl
      · change x ∈ A at hx
        change y ∈ A at hy
        simp [branchAt, sharedLevel, sharedLevelForest, labels, hx, hy]
    | fork p P =>
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with ⟨w,hw,rfl⟩ | rfl | rfl
      · exact step_old_level_forest hw hzx hzy
      · simp [sharedLevel, sharedLevelForest, twig, labels, hzx, hzy]
      · simp [branchAt, sharedLevel, sharedLevelForest, hx, hy]
  termination_by structural T

  private theorem step_old_level_forest {x y z : N} {u a : Level} {P : Forest} {s : Step Forest}
      (hs : s ∈ forestSteps z u a P) (hzx : x ≠ z) (hzy : y ≠ z) :
      sharedLevelForest x y a s.result = sharedLevelForest x y a P := by
    cases P with
    | nil => simp [forestSteps] at hs
    | cons T P =>
      simp only [forestSteps,List.mem_append,List.mem_map] at hs
      rcases hs with ⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩
      · dsimp only [Step.map,sharedLevelForest]
        rw [step_names _ _ _ _ hw]
        simp only [Multiset.mem_cons, hzx, hzy, false_or]
        split
        · rename_i h
          exact step_old_level hw h.1 h.2 hzx hzy
        · rfl
      · dsimp only [Step.map,sharedLevelForest]
        rw [step_old_level_forest hw hzx hzy]
  termination_by structural P
end

private theorem route_old_level {x y : N} {a : Level} {T : Tree} {L : List (N × Level)}
    {R : Route N} (hR : R ∈ routes a L T) (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hf : ∀ z ∈ L, x ≠ z.1 ∧ y ≠ z.1) : R.tree.sharedLevel x y = T.sharedLevel x y := by
  induction L generalizing T R with
  | nil =>
    have he : R = ⟨[],T⟩ := by simpa only [routes,List.mem_singleton] using hR
    subst R
    rfl
  | cons e L ih =>
    obtain ⟨z,u⟩ := e
    rw [routes] at hR
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have hm (v : N) (hv : v ∈ T.labels) : v ∈ s.result.labels := by
      rw [step_names _ _ _ _ hs]
      exact Multiset.mem_cons_of_mem hv
    exact (ih hr (hm x hx) (hm y hy) (fun w hw => hf w (List.mem_cons_of_mem _ hw))).trans
      (step_old_level hs hx hy (hf _ List.mem_cons_self).1 (hf _ List.mem_cons_self).2)

private theorem slot_old (m : Mix) (b : Label) {z : N × Level} (hz : z ∈ m.frame.slots) :
    (.inl b : N) ≠ z.1 := by
  have h := List.mem_map_of_mem (f := Prod.fst) hz
  rw [m.frame.fresh] at h
  intro he
  rw [← he] at h
  simp [marks,mark] at h

private theorem base_labels (m : Mix) : m.frame.tree.labels = (chart m.aug m.q m.p 0).labels := by
  rw [← frame_chart, RightFrame.treeAt, CompactTree.retime_labels]

private theorem side_base (m : Mix) (u : Bool) : side u ∈ m.frame.tree.labels := by
  rw [base_labels]
  cases m.aug <;> cases u <;> simp [chart, chartNode, scalarPairTree, twig, labels, forestLabels]
private theorem extra_base (m : Mix) (hm : m.aug = true) (u : Bool) : extra u ∈ m.frame.tree.labels := by
  rw [base_labels, hm]
  cases u <;> simp [chart, chartNode, scalarPairTree, twig, labels, forestLabels]

private theorem frame_distinct (m : Mix) (hq : 0 < m.q) (hp : m.q < m.p) :
    (m.frame.tree.windowForks univ).Nodup := by
  apply Multiset.Nodup.of_map (frameClocks m 0)
  rw [← map_tree_clocks, ← RightFrame.treeAt, frame_chart]
  cases m.aug <;> simp [chart, chartNode, scalarPairTree, twig, windowForks, CompactForest.windowForks,
    ne_of_gt hq, ne_of_gt (hq.trans hp), hp.ne]

private theorem route_label_facts (m : Mix) (R : Route N) (hR : R ∈ m.panels) :
    R.tree.labels.Nodup ∧ ∀ x ∈ observed m, x ∈ R.tree.labels := by
  have hL := route_names hR
  rw [m.frame.fresh, base_labels] at hL
  rw [hL]
  constructor
  · refine Multiset.nodup_add.mpr ⟨?_,?_,?_⟩
    · apply Multiset.coe_nodup.mpr
      simp [marks, mark, List.nodup_cons, m.neq]
    · cases m.aug <;> simp [chart, chartNode, scalarPairTree, twig, labels, forestLabels, a,b,e,jointInclusion]
    · apply Multiset.disjoint_left.mpr
      intro z hz
      simp only [marks, mark, List.cons_append, List.nil_append, Multiset.mem_coe, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> cases m.aug <;>
        simp [chart, chartNode, scalarPairTree, twig, labels, forestLabels]
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases retained_cases h with ⟨u,rfl⟩ | ⟨u,rfl⟩
      · exact Multiset.mem_add.mpr (Or.inr (base_labels m ▸ side_base m u))
      · cases hA : m.aug <;> cases u <;> simp [hA, current, marks, chart, chartNode, scalarPairTree,
            twig, labels, forestLabels]
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> simp [marks]

private theorem gate_live (m : Mix) (R : Route N)
    (h : clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree ≠ 0) :
    R.tree.sharedLevel (mark m.j false) (mark m.j true) = m.frame.vertex := by
  unfold clockGateProduct mixedSplitGates at h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one, mul_ne_zero_iff] at h
  have H := h.2
  change (if R.tree.shareLeaf (mark m.j false) (mark m.j true) then (0 : ℝ) else
    hardClockGate m.frame.vertex (R.tree.sharedLevel (mark m.j false) (mark m.j true))) ≠ 0 at H
  by_cases hLeaf : R.tree.shareLeaf (mark m.j false) (mark m.j true)
  · exact (H (ite_eq_left hLeaf)).elim
  · by_contra hc
    exact H (by simp [hardClockGate,hLeaf,hc])

private structure CurrentFork (m : Mix) (R : Route N) where
  slot : Level
  at_base : slot ∈ m.frame.tree.forkNodes
  top : slot < 1
  clock : m.start slot = m.p
  split : R.tree.sharedLevel (current m false) (current m true) = slot
  anchor : Below slot (.inl a) True R.tree
  sides : ∀ u, Below slot (side u) False R.tree

private theorem make_current_fork (m : Mix) (R : Route N) (hR : R ∈ m.panels)
    (hq : 0 < m.q) (hqp : m.q < m.p) (hp : m.p < 1)
    (hg : clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree ≠ 0) :
    Nonempty (CurrentFork m R) := by
  let σ := frameClocks m 0
  have hσ : σ 1 = 1 := frame_top m 0
  have hf : m.frame.tree.retimeClocks σ = chart m.aug m.q m.p 0 := frame_chart m 0
  have hLift (v : Level) (hv : v ∈ m.frame.tree.forkNodes) (z : Label) (P : Prop)
      (h : Below (σ v) (.inl z) P (chart m.aug m.q m.p 0)) : Below v (.inl z) P R.tree := by
    have he := below_symbol σ m.frame.tree v (.inl z) P (hf.symm ▸ h)
    exact he.route hR (fun w hw => ⟨fun h => (m.frame.unused.2 w hw).2 (h.symm ▸ hv),slot_old m z hw⟩)
  cases ha : m.aug
  · let v := m.frame.vertex
    have hZ : σ v = 0 := Function.update_self ..
    refine ⟨⟨v, m.frame.point, lt_of_le_of_ne v.property.2 m.frame.top_ne.symm,
      Function.update_self .., ?_, ?_, fun u => ?_⟩⟩
    · simpa only [current, ha, Bool.false_eq_true, ite_false] using (gate_live m R hg)
    · apply hLift v m.frame.point
      simp [ha, hZ, chart, chartNode, scalarPairTree, Below, BelowForest, labels, forestLabels, twig, hq.ne']
    · apply hLift v m.frame.point
      cases u <;> simp [ha, hZ, chart, chartNode, scalarPairTree, Below, BelowForest, labels, forestLabels,
        twig, hq.ne', a,b,e,jointInclusion]
  · let v := m.frame.tree.sharedLevel (extra false) (extra true)
    have hZ : σ v = m.p := by
      rw [show σ v = (m.frame.tree.retimeClocks σ).sharedLevel (extra false) (extra true) from
        (CompactTree.retime_sharedLevel σ hσ _ _ _).symm, hf, ha]
      simp [chart, chartNode, scalarPairTree, sharedLevel, sharedLevelForest, labels, forestLabels,
        twig, a,b,e,jointInclusion]
    have ht : v ≠ 1 := fun h => hp.ne (hZ.symm.trans (h ▸ hσ))
    have hv : v ∈ m.frame.tree.forkNodes := (Finset.mem_insert.mp (sharedLevel_in_slots _ _ _)).resolve_left ht
    have hne : v ≠ m.frame.vertex := fun h => (hq.trans hqp).ne'
      (hZ.symm.trans (h ▸ (show σ m.frame.vertex = 0 from Function.update_self ..)))
    have hstart : m.start v = m.p := by
      exact (Function.update_of_ne hne _ _).trans ((Function.update_of_ne hne _ _).symm.trans hZ)
    refine ⟨⟨v, hv, lt_of_le_of_ne v.property.2 ht, hstart, ?_, ?_, fun u => ?_⟩⟩
    · simpa only [current,ha,ite_true] using
        route_old_level hR (extra_base m ha false) (extra_base m ha true)
          (fun z hz => ⟨slot_old m _ hz,slot_old m _ hz⟩)
    · apply hLift v hv
      simp [ha,hZ,chart,chartNode,scalarPairTree,Below,BelowForest,labels,forestLabels,twig,hqp.ne]
    · apply hLift v hv
      cases u <;> simp [ha,hZ,chart,chartNode,scalarPairTree,Below,BelowForest,labels,forestLabels,twig,
        hqp.ne,a,b,e,jointInclusion]

private structure Fork (T : Tree) (v : Level) where
  stem : Spine N
  forest : Forest
  tree_eq : T = stem.plug (.fork v forest)
  avoids : stem.avoidsWindow {v}
  fresh : forest.windowForks {v} = 0

private theorem has_fork {T : Tree} {v : Level} (hn : (T.windowForks univ).Nodup)
    (hv : v ∈ T.forkNodes) : Nonempty (Fork T v) := by
  obtain ⟨S,P,he,hs,hp⟩ := T.windowFork_unique_spine {v} v (unique_slot hn hv)
  exact ⟨⟨S,P,he,hs,hp⟩⟩
private theorem fork_nodup {T : Tree} {v : Level} (K : Fork T v)
    (hn : T.labels.Nodup) : (forestLabels K.forest).Nodup := by
  rw [K.tree_eq, Heat.Spine.plug_labels] at hn
  exact (Multiset.nodup_add.mp hn).2.1

private theorem fork_retime {T : Tree} {v : Level} (K : Fork T v) (σ : Times) :
    T.retimeClocks σ = (K.stem.retimeClocks σ).plug (.fork (σ v) (K.forest.retimeClocks σ)) := by
  exact (congrArg (CompactTree.retimeClocks σ) K.tree_eq).trans (Heat.Spine.retime_plug ..)

private theorem separated_of_children {x y : N} (P : Forest)
    (h : ∀ V ∈ P.trees, ¬ (x ∈ V.labels ∧ y ∈ V.labels)) : separatedAtFork x y P := by
  cases P with
  | nil => trivial
  | cons V P =>
    exact ⟨h V List.mem_cons_self, separated_of_children P
      (fun A hA => h A (List.mem_cons_of_mem _ hA))⟩
termination_by structural P

private theorem separated_retime {x y : N} (P : Forest) (σ : Times) (h : separatedAtFork x y P) :
    separatedAtFork x y (P.retimeClocks σ) := by
  cases P with
  | nil => trivial
  | cons V P =>
    exact ⟨fun he => h.1 (by simpa only [CompactTree.retime_labels] using he),
      separated_retime P σ h.2⟩
termination_by structural P

private theorem fork_pair {T : Tree} {v : Level} (K : Fork T v)
    (hv : v < 1) (hn : T.labels.Nodup) {x y : N} (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (he : T.sharedLevel x y = v) :
    x ∈ forestLabels K.forest ∧ y ∈ forestLabels K.forest ∧ separatedAtFork x y K.forest := by
  let A : Tree := .fork v K.forest
  have hT : T = K.stem.plug A := K.tree_eq
  have hS := K.stem.excludesClock_of_avoidsWindow {v} v (Set.mem_singleton _) K.avoids
  have hBoth := K.stem.mem_of_sharedLevel_excluded A v hv hS x y (hT ▸ hx) (hT ▸ hy) (hT ▸ he)
  refine ⟨hBoth.1, hBoth.2, separated_of_children _ (fun V hV hB => ?_)⟩
  have hi := K.stem.level_in_plug A (hT ▸ hn) hBoth.1 hBoth.2
  have hj := CompactForest.sameChild_level (fork_nodup K hn) v hV hB.1 hB.2
  have hnF : v ∉ forestForkNodes K.forest := by
    intro hm
    have ht := (CompactForest.mem_windowForks {v} v K.forest).mpr ⟨Set.mem_singleton _, hm⟩
    simp only [K.fresh, Multiset.notMem_zero] at ht
  have hchild (P : Forest) (h : V ∈ P.trees) : V.forkNodes ⊆ forestForkNodes P := by
    induction P using CompactForest.rec (motive_1 := fun _ => True) with
    | leaf | fork => trivial
    | nil => exact (List.not_mem_nil h).elim
    | cons U P _ ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Finset.subset_union_left
      · exact (ih h).trans Finset.subset_union_right
  have hnV : v ∉ V.forkNodes := fun hm => hnF (hchild K.forest hV hm)
  exact (V.sharedLevel_ne_noClock v hv x y hnV) (hj.symm.trans (hi.symm.trans (hT ▸ he)))

private theorem fork_inside_ge {T : Tree} {v : Level} (K : Fork T v) (hn : T.labels.Nodup)
    {σ : Times} (hTop : σ 1 = 1) (hO : (T.retimeClocks σ).forward 0)
    {x y : N} (hx : x ∈ forestLabels K.forest) (hy : y ∈ forestLabels K.forest) :
    σ v ≤ σ (T.sharedLevel x y) := by
  let S := K.stem.retimeClocks σ
  let P := K.forest.retimeClocks σ
  have he : T.retimeClocks σ = S.plug (.fork (σ v) P) := fork_retime K σ
  rw [he] at hO
  have hf := (S.clockOrdered_plug 0 (.fork (σ v) P)).mp hO
  have hn' : (S.plug (.fork (σ v) P)).labels.Nodup := by
    rw [← he, CompactTree.retime_labels]
    exact hn
  have hx' : x ∈ (CompactTree.fork (σ v) P).labels := by
    change x ∈ forestLabels (K.forest.retimeClocks σ)
    rwa [CompactForest.retime_labels]
  have hy' : y ∈ (CompactTree.fork (σ v) P).labels := by
    change y ∈ forestLabels (K.forest.retimeClocks σ)
    rwa [CompactForest.retime_labels]
  rw [← CompactTree.retime_sharedLevel σ hTop, he, S.level_in_plug _ hn' hx' hy']
  exact Heat.Spine.sharedLevel_ge_clock x y (σ v) (.fork (σ v) P) ⟨le_rfl, hf.2.2.2⟩

private theorem fork_cross_le {T : Tree} {v : Level} (K : Fork T v) (hn : T.labels.Nodup)
    {σ : Times} (hTop : σ 1 = 1) (ho : (T.retimeClocks σ).forward 0)
    {x y : N} (hx : x ∈ forestLabels K.forest) (hy : y ∉ forestLabels K.forest)
    (hY : y ∈ T.labels) : σ (T.sharedLevel x y) ≤ σ v := by
  let S := K.stem.retimeClocks σ
  let P := K.forest.retimeClocks σ
  have he : T.retimeClocks σ = S.plug (.fork (σ v) P) := fork_retime K σ
  rw [he] at ho
  rw [← CompactTree.retime_sharedLevel σ hTop, he]
  have hn' : (S.plug (.fork (σ v) P)).labels.Nodup := by
    rwa [← he, CompactTree.retime_labels]
  have hx' : x ∈ (CompactTree.fork (σ v) P).labels := by
    change x ∈ forestLabels (K.forest.retimeClocks σ)
    rwa [CompactForest.retime_labels]
  have hy' : y ∉ (CompactTree.fork (σ v) P).labels := by
    change y ∉ forestLabels (K.forest.retimeClocks σ)
    rwa [CompactForest.retime_labels]
  have hY' : y ∈ (S.plug (.fork (σ v) P)).labels := by
    rwa [← he, CompactTree.retime_labels]
  obtain ⟨hS,_,hcut,_⟩ := (S.clockOrdered_plug 0 (.fork (σ v) P)).mp ho
  exact (S.sharedLevel_cross_le_cut 0 _ hS hn' hx' hy' hY').trans hcut

private theorem fork_label {T : Tree} {v : Level} (K : Fork T v) {x : N}
    (h : x ∈ forestLabels K.forest) : x ∈ T.labels :=
  K.tree_eq.symm ▸ K.stem.mem_plug (.fork v K.forest) h

private theorem fixed_anchor (m : Mix) {R : Route N} (C : CurrentFork m R)
    (K : Fork R.tree C.slot) (Y : Fork R.tree (m.slot R)) (hn : R.tree.labels.Nodup)
    {τ : Times} (hTop : τ 1 = 1) (ho : (R.tree.retimeClocks τ).forward 0)
    (hτ : τ C.slot < τ (m.slot R))
    (hInside : ∃ u, mark m.i u ∈ forestLabels K.forest)
    (hOff : ∀ u, mark m.i u ∈ forestLabels Y.forest) :
    ∃ (x : N) (J : Tree), x ∈ forestLabels Y.forest ∧ x ∈ forestLabels K.forest ∧
      m.slot R ∉ J.forkNodes ∧ R.tree.trimKeep (fun z => z ∈ retained m ∨ z = x) = some J := by
  obtain ⟨u,hu⟩ := hInside
  have hYin (z : N) (hz : z ∈ forestLabels Y.forest) : z ∈ forestLabels K.forest := by
    by_contra he
    exact (hτ.not_ge ((fork_inside_ge Y hn hTop ho (hOff u) hz).trans
      (fork_cross_le K hn hTop ho hu he (fork_label Y hz))))
  have hOnly (x y : N) (hx : x ∈ forestLabels Y.forest) (hy : y ∈ forestLabels Y.forest)
      (hx' : x ∈ retained m) (hy' : y ∈ retained m) : x = y := by
    have hw (z : N) (hz : z ∈ forestLabels Y.forest) (hr : z ∈ retained m) : ∃ b, z = current m b := by
      rcases retained_cases hr with ⟨b,rfl⟩ | h
      · exact False.elim (((K.tree_eq ▸ C.sides b).in_fork K.stem).1 (hYin _ hz))
      · exact h
    obtain ⟨b,rfl⟩ := hw x hx hx'
    obtain ⟨c,rfl⟩ := hw y hy hy'
    have hle := fork_inside_ge Y hn hTop ho hx hy
    cases b <;> cases c
    · rfl
    · rw [C.split] at hle
      exact (hτ.not_ge hle).elim
    · rw [sharedLevel_comm, C.split] at hle
      exact (hτ.not_ge hle).elim
    · rfl
  obtain ⟨l,B,hB⟩ := Y.forest.exists_indexed
  have hS := Y.stem.excludesClock_of_avoidsWindow {m.slot R} (m.slot R) (mem_singleton _) Y.avoids
  have hNo : m.slot R ∉ forestForkNodes Y.forest := by
    intro hv
    have ht := (CompactForest.mem_windowForks {m.slot R} (m.slot R) Y.forest).mpr ⟨mem_singleton _, hv⟩
    simp only [Y.fresh, Multiset.notMem_zero] at ht
  have hOff' (i : Fin l) : m.slot R ∉ (B i).forkNodes :=
    fun hi => hNo (hB ▸ indexed_node B i hi)
  obtain ⟨x,j,J,hx,hJ,hTrim⟩ := trim_late_anchor B Y.stem (m.slot R) hS hOff'
    (fun z => z ∈ retained m) (hB ▸ fork_nodup Y hn)
    (fun i j ⟨x,hx,hxr⟩ ⟨y,hy,hyr⟩ => by
      have hm (k : Fin l) {z : N} (hz : z ∈ (B k).labels) : z ∈ forestLabels Y.forest :=
        hB.symm ▸ (mem_indexedForest_labels B z).mpr ⟨k,hz⟩
      have he := hOnly x y (hm i hx) (hm j hy) hxr hyr
      exact Cubic.unique_child_index B (hB ▸ fork_nodup Y hn) hx (he.symm ▸ hy))
    (mark m.i false) (hB ▸ hOff false)
  have hx' : x ∈ forestLabels Y.forest := hB.symm ▸ (mem_indexedForest_labels B x).mpr ⟨j,hx⟩
  exact ⟨x,J,hx',hYin _ hx',hJ,
    (congrArg (CompactTree.trimKeep (fun z => z ∈ retained m ∨ z = x)) Y.tree_eq).trans (hB.symm ▸ hTrim)⟩

variable {s : ShortScope} {n : ℕ}

local instance : DecidableEq N := Classical.decEq _

private abbrev Native (d : ShortOrderedData s n) := AnisotropicDisorderBrownianSample d.D.N
private abbrev State (d : ShortOrderedData s n) := AnisotropicObservationState d.D.N
private abbrev Focus := LeafFocus N
private abbrev Spins (d : ShortOrderedData s n) := N → Configuration d.D.N
private abbrev Read (d : ShortOrderedData s n) (M : Finset N) := Assignment (Configuration d.D.N) M
private abbrev ALaw (d : ShortOrderedData s n) (F : Focus) := anchoredLaw d.D (rho_pos d) F.stem
private abbrev AOutcome (d : ShortOrderedData s n) (F : Focus) := AnchoredOutcome d.D F.stem
private abbrev FLaw (d : ShortOrderedData s n) (S : (Spine N)) (q : Level) (P : Forest) :=
  S.forkLaw (trialCompleted d.D (rho_pos d)) d.D.profile.val d.D.s q P
private abbrev FOutcome (d : ShortOrderedData s n) (S : (Spine N)) (P : Forest) :=
  Native d × (Heat.Spine.SideOutcome d.D.N S × Heat.Spine.ForkOutcome d.D.N P)

private def nativeAt (d : ShortOrderedData s n) (q : Level) (ω : Native d) : State d :=
  anisotropicNativeObservation (trialCompleted d.D (rho_pos d)) d.D.profile.val q ω

private theorem nativeAt_adapted (d : ShortOrderedData s n) (q : Level) :
    Measurable[anisotropicBrownianFiltration d.D.N (q : ℝ).toNNReal] (nativeAt d q) :=
  adapted_anisotropicNativeObservation _ _ _

private def aSpins (d : ShortOrderedData s n) (F : Focus) (ω : AOutcome d F) : Spins d :=
  anchoredSpins d.D F.stem F.terminal ω

private def fSpins (d : ShortOrderedData s n) (S : (Spine N)) (q : Level) (P : Forest)
    (ω : FOutcome d S P) : Spins d :=
  readName (S.continuationShape (.fork q P)) (S.readFork q P ω)

private def aRead (d : ShortOrderedData s n) (F : Focus) (M : Finset N) (ω : AOutcome d F) :
    Native d × Read d M := (ω.1.1, fun x => aSpins d F ω x)

private def fRead (d : ShortOrderedData s n) (S : (Spine N)) (q : Level) (P : Forest) (M : Finset N)
    (ω : FOutcome d S P) : State d × Read d M :=
  (nativeAt d q ω.1, fun x => fSpins d S q P ω x)
private theorem aRead_meas (d : ShortOrderedData s n) (F : Focus) (M : Finset N) :
    Measurable (aRead d F M) :=
  measurable_fst.fst.prodMk (Measurable.of_eval fun x =>
    anchoredSpins_measurable d.D F.stem F.terminal x)

private theorem fRead_meas (d : ShortOrderedData s n) (S : (Spine N)) (q : Level) (P : Forest) (M : Finset N) :
    Measurable (fRead d S q P M) := by
  let _ := outcomeSingleton (S := Configuration d.D.N) (S.continuationShape (.fork q P))
  exact ((nativeAt_adapted d q).mono ((anisotropicBrownianFiltration d.D.N).le _) le_rfl
      |>.comp measurable_fst).prodMk
    ((measurable_of_finite (fun u : Outcome (Configuration d.D.N) (S.continuationShape (.fork q P)) =>
      (fun x : M => readName (S.continuationShape (.fork q P)) u x : Read d M))).comp
        (S.readFork_measurable q P))

private theorem product_map_eq {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {P : Measure α} {Q : Measure β}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {a : α → γ × δ} {b : β → γ × δ}
    (ha : Measurable a) (hb : Measurable b)
    (h : ∀ (W : γ → ℝ) (G : δ → ℝ), Measurable W → (∀ x, ‖W x‖ ≤ 1) →
      (∫ x, W (a x).1 * G (a x).2 ∂P) = ∫ x, W (b x).1 * G (b x).2 ∂Q) :
    P.map a = Q.map b := by
  apply Measure.ext_prod
  intro A B hA hB
  have he (x : γ × δ) :
      (A ×ˢ B).indicator (1 : γ × δ → ℝ) x =
        A.indicator (1 : γ → ℝ) x.1 * B.indicator (1 : δ → ℝ) x.2 := by
    by_cases hx : x.1 ∈ A <;> by_cases hy : x.2 ∈ B <;> simp [hx, hy]
  have hW : Measurable (A.indicator (1 : γ → ℝ)) := measurable_const.indicator hA
  have hWB (x : γ) : ‖A.indicator (1 : γ → ℝ) x‖ ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [hx]
  have hAB : MeasurableSet (A ×ˢ B) := hA.prod hB
  have hABm : Measurable ((A ×ˢ B).indicator (1 : γ × δ → ℝ)) := measurable_const.indicator hAB
  have hh : (P.map a).real (A ×ˢ B) = (Q.map b).real (A ×ˢ B) := by
    rw [← integral_indicator_one hAB, ← integral_indicator_one hAB,
      integral_map ha.aemeasurable hABm.aestronglyMeasurable,
      integral_map hb.aemeasurable hABm.aestronglyMeasurable]
    simp_rw [he]
    exact h _ _ hW hWB
  have hi := congrArg ENNReal.ofReal hh
  rwa [measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at hi

private theorem integral_of_same_map {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure α} {Q : Measure β} {a : α → γ} {b : β → γ}
    (ha : Measurable a) (hb : Measurable b) (h : P.map a = Q.map b)
    (f : γ → ℝ) (hf : Measurable f) :
    (∫ x, f (a x) ∂P) = ∫ x, f (b x) ∂Q := by
  rw [← integral_map ha.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hb.aemeasurable hf.aestronglyMeasurable, h]

private theorem aRead_eval (d : ShortOrderedData s n) {T : Tree} {a : N} {F : Focus}
    (hF : T.focus a = some F) (hn : T.labels.Nodup)
    (M : Finset N) (hM : ∀ x ∈ M, x ∈ T.labels) (G : Read d M → ℝ)
    (W : Native d → ℝ) (hW : Measurable W) {C : ℝ} (hC : ∀ ω, ‖W ω‖ ≤ C) :
    T.anchoredNamed (trialCompleted d.D (rho_pos d)) d.D.profile.val d.D.s a M G W =
      ∫ ω, W (aRead d F M ω).1 * G (aRead d F M ω).2 ∂ALaw d F := by
  have ht := (T.focus_facts a F hF).1
  have hc (x : N) (hx : x ∈ M) : (F.stem.plug (.leaf F.terminal)).labels.count x = 1 := by
    rw [← ht]
    exact Multiset.count_eq_one_of_mem hn (hM x hx)
  rw [CompactTree.anchoredNamed, hF, Option.elim_some,
    Heat.Spine.anchoredNamed_sideLaw _ _ _ _ _ _ _ _ hW hC hc]
  rfl

private theorem fork_prefix_law (d : ShortOrderedData s n) (S : (Spine N)) (q : Level) (P : Forest)
    {a : N} (ha : a ∈ forestLabels P) {F : Focus}
    (hF : (S.plug (.fork q P)).focus a = some F)
    (ho : (S.plug (.fork q P)).forward 0) (hn : (S.plug (.fork q P)).labels.Nodup)
    (M : Finset N) (hM : ∀ x ∈ M, x ∈ (S.plug (.fork q P)).labels) :
    let f := fun ω => (nativeAt d q (aRead d F M ω).1, (aRead d F M ω).2)
    (ALaw d F).map f = (FLaw d S q P).map (fRead d S q P M) := by
  intro f
  let _ := anchoredLaw_probability d.D (rho_pos d) F.stem
  let _ := S.forkLaw_probability (trialCompleted d.D (rho_pos d)) d.D.profile.val d.D.s q P
  have hm : Measurable f := by
    have h := (nativeAt_adapted d q).mono ((anisotropicBrownianFiltration d.D.N).le _) le_rfl
    exact (h.comp (aRead_meas d F M).fst).prodMk (aRead_meas d F M).snd
  apply product_map_eq hm (fRead_meas d S q P M)
  intro W G hW hB
  let w : Native d → ℝ := W ∘ nativeAt d q
  have hwm : Measurable[anisotropicBrownianFiltration d.D.N (q : ℝ).toNNReal] w :=
    hW.comp (nativeAt_adapted d q)
  have hwg := hwm.mono ((anisotropicBrownianFiltration d.D.N).le _) le_rfl
  have hc (x : N) (hx : x ∈ M) : (S.plug (.fork q P)).labels.count x = 1 :=
    Multiset.count_eq_one_of_mem hn (hM x hx)
  exact (aRead_eval d hF hn M hM G w hwg (fun v => hB _)).symm.trans
    (CompactTree.anchoredNamed_at_fork _ _ _ S q P a ha ho hn M G hc w hwm (fun v => hB _))

private theorem trim_read_law (d : ShortOrderedData s n) (T J : Tree) (σ : Times) (v q : Level)
    (keep : N → Prop) {a : N} (ha : a ∈ T.labels) (hk : keep a)
    (hn : T.labels.Nodup) (hTrim : T.trimKeep keep = some J) (hv : v ∉ J.forkNodes)
    (ho : (T.retimeClocks (Function.update σ v q)).forward 0) {F E : Focus}
    (hF : (T.retimeClocks (Function.update σ v q)).focus a = some F)
    (hE : (J.retimeClocks σ).focus a = some E) (hJ : J.labels.Nodup)
    (M : Finset N) (hM : ∀ x ∈ M, keep x) (hMT : ∀ x ∈ M, x ∈ T.labels)
    (hMJ : ∀ x ∈ M, x ∈ J.labels) :
    (ALaw d F).map (aRead d F M) = (ALaw d E).map (aRead d E M) := by
  let _ := anchoredLaw_probability d.D (rho_pos d) F.stem
  let _ := anchoredLaw_probability d.D (rho_pos d) E.stem
  apply product_map_eq (aRead_meas d F M) (aRead_meas d E M)
  intro W G hW hB
  exact (aRead_eval d hF (by simpa only [CompactTree.retime_labels] using hn) M
    (fun x hx => by simpa only [CompactTree.retime_labels] using hMT x hx) G W hW hB).symm.trans
    ((CompactTree.anchoredNamed_trim_moving _ _ _ a T J keep hk hTrim hn ha
      M hM G W σ v q hv ho).trans
      (aRead_eval d hE (by simpa only [CompactTree.retime_labels] using hJ) M
        (fun x hx => by simpa only [CompactTree.retime_labels] using hMJ x hx) G W hW hB))

private theorem fSpins_active (d : ShortOrderedData s n) (S : (Spine N)) (q : Level) (P : Forest)
    (hn : (S.plug (.fork q P)).labels.Nodup) (x : N) (hx : x ∈ forestLabels P) (ω : FOutcome d S P) :
    fSpins d S q P ω x = forestReadName (Configuration d.D.N) (forestShapeOf P).1 x ω.2.2 := by
  let V := S.continuationShape (.fork q P)
  have hV : (shapeLabels V).count x ≤ 1 := by
    rw [S.continuationShape_labels]
    exact Multiset.nodup_iff_count_le_one.mp hn x
  have hP : (forestShapeLabels (forestShapeOf P).1).count x ≤ 1 := by
    change ((forestShapeLabels S.sideShape + (forestShapeLabels (forestShapeOf P).1 + 0))).count x ≤ 1 at hV
    simp only [Multiset.add_zero, Multiset.count_add] at hV
    omega
  have hx' : x ∈ forestShapeLabels (forestShapeOf P).1 := by
    rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]
    exact hx
  obtain ⟨s,hs⟩ := occursForest_exists x (forestShapeOf P).1 ω.2.2 hx'
  exact (readName_of_occurs V (S.readFork q P ω) x hV (.inr (.inl hs))).trans
    (readName_of_occurs (.fork (forestShapeOf P).1) ω.2.2 x hP hs).symm

private theorem fSpins_exterior (d : ShortOrderedData s n) (S : (Spine N)) (q : Level) (P : Forest)
    (hn : (S.plug (.fork q P)).labels.Nodup) {x : N}
    (hx : x ∈ (S.plug (.fork q P)).labels) (he : x ∉ forestLabels P)
    (ω : FOutcome d S P) :
    fSpins d S q P ω x = forestReadName (Configuration d.D.N) S.sideShape x ω.2.1 := by
  let V := S.continuationShape (.fork q P)
  have hV : (shapeLabels V).count x ≤ 1 := by
    rw [S.continuationShape_labels]
    exact Multiset.nodup_iff_count_le_one.mp hn x
  have hS : (forestShapeLabels S.sideShape).count x ≤ 1 := by
    change ((forestShapeLabels S.sideShape + (forestShapeLabels (forestShapeOf P).1 + 0))).count x ≤ 1 at hV
    simp only [Multiset.add_zero, Multiset.count_add] at hV
    omega
  have hx' : x ∈ forestShapeLabels S.sideShape := by
    rw [Heat.Spine.sideShape_labels]
    rw [Heat.Spine.plug_labels, Multiset.mem_add] at hx
    exact hx.resolve_right he
  obtain ⟨s,hs⟩ := occursForest_exists x S.sideShape ω.2.1 hx'
  exact (readName_of_occurs V (S.readFork q P ω) x hV (.inl hs)).trans
    (readName_of_occurs (.fork S.sideShape) ω.2.1 x hS hs).symm

private def pairValue (d : ShortOrderedData s n) (q : Level) (x y : N) (w : Spins d) : ℝ :=
  centeredDrawOverlap d.D q (w x,w y)

private def clipWeight (d : ShortOrderedData s n) (m : Mix) (w : Spins d) : ℝ :=
  centeredPairClipAt d.D d.H m.q (w (side false)) (w (side true))

private def currentWeight (d : ShortOrderedData s n) (m : Mix) (v : Native d × Read d (retained m)) : ℝ :=
  let w := readAssignment v.2
  clipWeight d m w * (pairValue d m.p (current m false) (current m true) w -
    anchorPredictor d.D (rho_pos d) m.p v.1)

private def forkPayoff (d : ShortOrderedData s n) (m : Mix) (t : Level)
    (v : State d × Read d (observed m)) : ℝ :=
  let w := readAssignment v.2
  (clipWeight d m w * (pairValue d m.p (current m false) (current m true) w -
    nativeForkPredictor d.D (rho_pos d) m.p v.1)) * pairValue d t (mark m.i false) (mark m.i true) w
private theorem currentWeight_meas (d : ShortOrderedData s n) (m : Mix) :
    Measurable (currentWeight d m) :=
  ((measurable_of_finite (fun w : Read d (retained m) => clipWeight d m (readAssignment w))).comp measurable_snd).mul
    (((measurable_of_finite (fun w : Read d (retained m) =>
      pairValue d m.p (current m false) (current m true) (readAssignment w))).comp measurable_snd).sub
      ((anchorPredictor_measurable d.D (rho_pos d) m.p).comp measurable_fst))

private theorem forkPayoff_meas (d : ShortOrderedData s n) (m : Mix) (t : Level) :
    Measurable (forkPayoff d m t) :=
  (((measurable_of_finite (fun w : Read d (observed m) => clipWeight d m (readAssignment w))).comp
    measurable_snd).mul (((measurable_of_finite (fun w : Read d (observed m) =>
      pairValue d m.p (current m false) (current m true) (readAssignment w))).comp measurable_snd).sub
      ((nativePairRead_measurable d.D (rho_pos d) m.p (centeredDrawOverlap d.D m.p)).comp measurable_fst))).mul
    ((measurable_of_finite (fun w : Read d (observed m) =>
      pairValue d t (mark m.i false) (mark m.i true) (readAssignment w))).comp measurable_snd)

private theorem weight_read (d : ShortOrderedData s n) (m : Mix) (F : Focus) (v : AOutcome d F) :
    currentWeight d m (aRead d F (retained m) v) = clipWeight d m (aSpins d F v) *
      (pairValue d m.p (current m false) (current m true) (aSpins d F v) -
        anchorPredictor d.D (rho_pos d) m.p v.1.1) := by
  dsimp only [currentWeight, clipWeight, pairValue]
  rw [read_mem _ (side_retained m false), read_mem _ (side_retained m true),
    read_mem _ (current_retained m false), read_mem _ (current_retained m true)]
  rfl

private theorem fork_read_to_anchor (d : ShortOrderedData s n) (m : Mix) (t : Level)
    (S : Spine N) (P : Forest) {x : N} (hx : x ∈ forestLabels P) {F : Focus}
    (hF : (S.plug (.fork m.p P)).focus x = some F) (ho : (S.plug (.fork m.p P)).forward 0)
    (hn : (S.plug (.fork m.p P)).labels.Nodup)
    (hM : ∀ z ∈ observed m, z ∈ (S.plug (.fork m.p P)).labels) :
    (∫ v, forkPayoff d m t (fRead d S m.p P (observed m) v) ∂FLaw d S m.p P) =
      ∫ v, currentWeight d m (aRead d F (retained m) v) *
        pairValue d t (mark m.i false) (mark m.i true) (aSpins d F v) ∂ALaw d F := by
  let f := fun v : AOutcome d F => (nativeAt d m.p (aRead d F (observed m) v).1, (aRead d F (observed m) v).2)
  have hm : Measurable f := by
    have h := (nativeAt_adapted d m.p).mono ((anisotropicBrownianFiltration d.D.N).le _) le_rfl
    exact (h.comp (aRead_meas d F (observed m)).fst).prodMk (aRead_meas d F (observed m)).snd
  rw [← integral_of_same_map hm (fRead_meas d S m.p P (observed m))
    (fork_prefix_law d S m.p P hx hF ho hn (observed m) hM) _ (forkPayoff_meas d m t)]
  apply integral_congr_ae (.of_forall fun v => ?_)
  rw [weight_read]
  dsimp only [forkPayoff, clipWeight, pairValue, f]
  rw [read_mem _ (side_observed m false),
    read_mem _ (side_observed m true),
    read_mem _ (current_observed m false),
    read_mem _ (current_observed m true),
    read_mem _ (mark_observed m false), read_mem _ (mark_observed m true)]
  rfl

private def physicalError (d : ShortOrderedData s n) (m : Mix) (T : Tree) : ℝ :=
  let G := d.Mtest m
  clippedProductMoment d.D (rho_pos d) d.D.profile.val
    (if m.aug then augmentedMixedTest d.D G m.p (.inr false) (.inr true) else G)
    (if m.aug then {m.i} else {m.i,m.j}) T -
  mixedProjectedMoment d.D (rho_pos d) G m.p a m.i (projectedNames e chosen m.i) T

private theorem marked_pair_value (d : ShortOrderedData s n) (T : Tree) (i : ℕ) (q : Level)
    (h₁ : ¬ T.shareLeaf (mark i false) (mark i true)) (h₂ : T.sharedLevel (mark i false) (mark i true) = q)
    (w : Spins d) : markedFluctuation d.D i T w = pairValue d q (mark i false) (mark i true) w := by
  rw [markedFluctuation, ite_eq_right h₁, h₂]
  rfl

private theorem clip_bound (d : ShortOrderedData s n) (m : Mix) (w : Spins d) : ‖clipWeight d m w‖ ≤ 2*d.H :=
  mix_test_bound d m (old w)
private theorem pair_bound (d : ShortOrderedData s n) (q : Level) (x y : N) (w : Spins d) :
    ‖pairValue d q x y w‖ ≤ 2 := centeredDrawOverlap_bound d.D q (w x,w y)

private theorem physical_read (d : ShortOrderedData s n) (m : Mix) (t : Level)
    (T : Tree) (ho : T.forward 0) (hn : T.labels.Nodup)
    (hM : ∀ z ∈ observed m, z ∈ T.labels) {F : Focus} (hF : T.focus (.inl a) = some F)
    (hI : ¬ T.shareLeaf (mark m.i false) (mark m.i true))
    (ht : T.sharedLevel (mark m.i false) (mark m.i true) = t)
    (hJ : m.aug = false → ¬ T.shareLeaf (mark m.j false) (mark m.j true))
    (hp : m.aug = false → T.sharedLevel (mark m.j false) (mark m.j true) = m.p) :
    physicalError d m T = ∫ v, currentWeight d m (aRead d F (retained m) v) *
      pairValue d t (mark m.i false) (mark m.i true) (aSpins d F v) ∂ALaw d F := by
  obtain ⟨he, ha⟩ := T.focus_facts (.inl a) F hF
  have ho' : (F.stem.plug (.leaf F.terminal)).forward 0 := he ▸ ho
  have hS := ((F.stem.clockOrdered_plug 0 (.leaf F.terminal)).mp ho').1
  let M := projectedNames e chosen m.i
  have hClip (z : Label) (hz : z ∈ clipNames) : (.inl z : N) ∈ M := by
    simp only [clipNames,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (projected_members _ _).mpr (Or.inl rfl)
    · exact (projected_members _ _).mpr (Or.inr (Or.inl rfl))
  have hMarks (u : Bool) : mark m.i u ∈ M := by
    cases u
    · exact (projected_members _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
    · exact (projected_members _ _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hM' (z : N) (hz : z ∈ M) : z ∈ (F.stem.plug (.leaf F.terminal)).labels := by
    rw [← he]
    apply hM
    rcases (projected_members _ _).mp hz with rfl | rfl | rfl | rfl
    · exact side_observed _ _
    · exact side_observed _ _
    · exact mark_observed _ _
    · exact mark_observed _ _
  dsimp only [physicalError]
  rw [clippedProductMoment_eq _ _ _ _ _ ho]
  cases hA : m.aug
  · simp only [Bool.false_eq_true, ite_false]
    have h := anchored_original_projection_error d.D (rho_pos d) (d.Mtest m) m.p a m.i m.j m.neq M
      F.stem F.terminal ha hS ho' (he ▸ hn) clipNames (clip_ext d m) hClip hM' hMarks
    dsimp only at h
    rw [← he] at h
    rw [h]
    apply integral_congr_ae (.of_forall fun v => ?_)
    rw [weight_read, marked_pair_value d T m.i t hI ht, marked_pair_value d T m.j m.p (hJ hA) (hp hA)]
    simp only [current, hA, Bool.false_eq_true, ite_false]
    exact mul_right_comm (clipWeight d m (aSpins d F v))
      (pairValue d t (mark m.i false) (mark m.i true) (aSpins d F v)) _
  · simp only [ite_true]
    rw [productMoment_one_eq_observedCharge]
    have h := anchored_augmented_projection_error d.D (rho_pos d) (d.Mtest m) m.p a (.inr false) (.inr true)
      m.i M F.stem F.terminal ha hS ho' (he ▸ hn) clipNames (clip_ext d m) hClip hM' hMarks
    dsimp only at h
    rw [← he] at h
    rw [h]
    apply integral_congr_ae (.of_forall fun v => ?_)
    rw [weight_read, marked_pair_value d T m.i t hI ht]
    simp only [current, hA, ite_true]
    exact mul_right_comm (clipWeight d m (aSpins d F v))
      (pairValue d t (mark m.i false) (mark m.i true) (aSpins d F v)) _

private theorem fork_spins_count (S : Spine N) (q : Level) (P : Forest)
    (hn : (S.plug (.fork q P)).labels.Nodup) {x : N} (hx : x ∈ forestLabels P) :
    (forestShapeLabels (forestShapeOf P).1).count x = 1 := by
  rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]
  apply Multiset.count_eq_one_of_mem _ hx
  rw [Spine.plug_labels] at hn
  exact (Multiset.nodup_add.mp hn).2.1

private theorem forkPayoff_exterior (d : ShortOrderedData s n) (m : Mix) (t : Level)
    (S : Spine N) (P : Forest) (ho : (S.plug (.fork m.p P)).forward 0)
    (hn : (S.plug (.fork m.p P)).labels.Nodup)
    (hM : ∀ z ∈ observed m, z ∈ (S.plug (.fork m.p P)).labels)
    (hx : ∀ b, current m b ∈ forestLabels P)
    (hs : separatedAtFork (current m false) (current m true) P)
    (he : ∀ b, side b ∉ forestLabels P ∧ mark m.i b ∉ forestLabels P) :
    (∫ v, forkPayoff d m t (fRead d S m.p P (observed m) v) ∂FLaw d S m.p P) = 0 := by
  let G (v : Spine.SideOutcome d.D.N S) : ℝ :=
    let w := fun x => forestReadName (Configuration d.D.N) S.sideShape x v
    clipWeight d m w * pairValue d t (mark m.i false) (mark m.i true) w
  let R := forkResidual d.D (rho_pos d) m.p P (current m false) (current m true)
  have hread (v : FOutcome d S P) :
      forkPayoff d m t (fRead d S m.p P (observed m) v) = G v.2.1 * R (v.1,v.2.2) := by
    simp only [forkPayoff, clipWeight, pairValue, G, R, forkResidual, forkPairTest]
    rw [read_mem _ (side_observed m false),
      read_mem _ (side_observed m true),
      read_mem _ (current_observed m false),
      read_mem _ (current_observed m true),
      read_mem _ (mark_observed m false), read_mem _ (mark_observed m true)]
    dsimp only [fRead]
    rw [fSpins_active d S m.p P hn _ (hx false), fSpins_active d S m.p P hn _ (hx true),
      fSpins_exterior d S m.p P hn (hM _ (side_observed m false)) (he false).1,
      fSpins_exterior d S m.p P hn (hM _ (side_observed m true)) (he true).1,
      fSpins_exterior d S m.p P hn (hM _ (mark_observed m false)) (he false).2,
      fSpins_exterior d S m.p P hn (hM _ (mark_observed m true)) (he true).2]
    have hA : nativeForkPredictor d.D (rho_pos d) m.p (nativeAt d m.p v.1) =
        anchorPredictor d.D (rho_pos d) m.p v.1 := rfl
    rw [hA]
    exact (mul_right_comm (clipWeight d m (fun x => forestReadName (Configuration d.D.N) S.sideShape x v.2.1))
      (pairValue d t (mark m.i false) (mark m.i true)
        (fun x => forestReadName (Configuration d.D.N) S.sideShape x v.2.1)) _).symm
  simp_rw [hread]
  let _ := forestOutcomeSingleton (S := Configuration d.D.N) S.sideShape
  exact S.forkResidual_known_integral_zero d.D (rho_pos d) m.p P
    ((S.clockOrdered_plug 0 (.fork m.p P)).mp ho).2.2.2 _ _ hs
    (fork_spins_count S m.p P hn (hx false)) (fork_spins_count S m.p P hn (hx true))
    (fun v => G v.2) ((measurable_of_finite G).comp measurable_snd) (B := 2*d.H*2)
    (fun v => by
      let w (x : N) := forestReadName (Configuration d.D.N) S.sideShape x v.2
      change ‖clipWeight d m w * pairValue d t (mark m.i false) (mark m.i true) w‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (clip_bound d m w) (pair_bound d t _ _ w) (norm_nonneg _)
        ((norm_nonneg _).trans (clip_bound d m w)))

private theorem residual_square (d : ShortOrderedData s n) (q : Level) (S : Spine N) (P : Forest)
    {a x y : N} (ha : a ∈ forestLabels P) {F : Focus} (hF : (S.plug (.fork q P)).focus a = some F)
    (ho : (S.plug (.fork q P)).forward 0) (hn : (S.plug (.fork q P)).labels.Nodup)
    (M : Finset N) (hM : ∀ z ∈ M, z ∈ (S.plug (.fork q P)).labels)
    (hxM : x ∈ M) (hyM : y ∈ M) (hx : x ∈ forestLabels P) (hy : y ∈ forestLabels P)
    (hs : separatedAtFork x y P) :
    (∫ v, (pairValue d q x y (aSpins d F v) - anchorPredictor d.D (rho_pos d) q v.1.1)^2
      ∂ALaw d F) = d.T q := by
  let f := fun v : AOutcome d F => (nativeAt d q (aRead d F M v).1, (aRead d F M v).2)
  have hm : Measurable f := by
    have h := (nativeAt_adapted d q).mono ((anisotropicBrownianFiltration d.D.N).le _) le_rfl
    exact (h.comp (aRead_meas d F M).fst).prodMk (aRead_meas d F M).snd
  let g (v : State d × Read d M) :=
    (pairValue d q x y (readAssignment v.2) - nativeForkPredictor d.D (rho_pos d) q v.1)^2
  have hg : Measurable g :=
    (((measurable_of_finite (fun w : Read d M => pairValue d q x y (readAssignment w))).comp
      measurable_snd).sub ((nativePairRead_measurable d.D (rho_pos d) q (centeredDrawOverlap d.D q)).comp
        measurable_fst)).pow_const 2
  calc
    _ = ∫ v, g (f v) ∂ALaw d F := by
      apply integral_congr_ae (.of_forall fun v => ?_)
      unfold g pairValue
      rw [read_mem _ hxM, read_mem _ hyM]
      rfl
    _ = ∫ v, g (fRead d S q P M v) ∂FLaw d S q P :=
      integral_of_same_map hm (fRead_meas d S q P M)
        (fork_prefix_law d S q P ha hF ho hn M hM) g hg
    _ = ∫ v, (forkResidual d.D (rho_pos d) q P x y (v.1,v.2.2))^2 ∂FLaw d S q P := by
      apply integral_congr_ae (.of_forall fun v => ?_)
      unfold g pairValue
      rw [read_mem _ hxM, read_mem _ hyM]
      dsimp only [fRead]
      rw [fSpins_active d S q P hn _ hx, fSpins_active d S q P hn _ hy]
      rfl
    _ = _ := by
      obtain ⟨_,hS,_,hP⟩ := (S.clockOrdered_plug 0 (.fork q P)).mp ho
      change _ = physicalThermalSquare d.D q
      rw [← Energy.drawThermal_integral_eq]
      have hmass (ω : Path.Point d.D) : ((S.trialSideKernel d.D) ω).real univ = 1 := by
        let _ := (S.trialSideKernel_markov d.D).isProbabilityMeasure ω
        exact probReal_univ
      simpa only [integral_const, hmass, one_smul, one_mul] using
        S.forkResidual_square_path d.D (rho_pos d) hS q P hP _ _ hs
          (fork_spins_count S q P hn hx) (fork_spins_count S q P hn hy) (fun _ => 1)
private theorem thermal_nonneg (d : ShortOrderedData s n) (t : Level) : 0 ≤ d.T t :=
  integral_nonneg fun _ => sq_nonneg _

private theorem bounded_lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ ω, ‖f ω‖ ≤ B) : MemLp f ⊤ μ :=
  MemLp.of_bound hm.aestronglyMeasurable B (.of_forall hb)

private theorem pair_lp (d : ShortOrderedData s n) (q : Level) (x y : N) (F : Focus) :
    MemLp (fun v => pairValue d q x y (aSpins d F v)) ⊤ (ALaw d F) := by
  let _ := anchoredLaw_probability d.D (rho_pos d) F.stem
  exact bounded_lp (anchoredSpins_function_measurable d.D F.stem F.terminal (pairValue d q x y))
    (fun _ => centeredDrawOverlap_bound ..)
private theorem predictor_lp (d : ShortOrderedData s n) (q : Level) (F : Focus) :
    MemLp (fun v : AOutcome d F => anchorPredictor d.D (rho_pos d) q v.1.1) ⊤ (ALaw d F) := by
  let _ := anchoredLaw_probability d.D (rho_pos d) F.stem
  exact bounded_lp ((anchorPredictor_measurable d.D (rho_pos d) q).comp measurable_fst.fst)
    (fun _ => anchorPredictor_bound ..)

private theorem current_lp (d : ShortOrderedData s n) (m : Mix) (F : Focus) :
    MemLp (fun v => currentWeight d m (aRead d F (retained m) v)) ⊤ (ALaw d F) := by
  let _ := anchoredLaw_probability d.D (rho_pos d) F.stem
  have hbound (v : AOutcome d F) : ‖currentWeight d m (aRead d F (retained m) v)‖ ≤ (2*d.H)*4 := by
    rw [weight_read, norm_mul]
    have hres : ‖pairValue d m.p (current m false) (current m true) (aSpins d F v) -
        anchorPredictor d.D (rho_pos d) m.p v.1.1‖ ≤ 4 :=
      (norm_sub_le _ _).trans ((add_le_add (pair_bound d m.p _ _ (aSpins d F v))
        (anchorPredictor_bound d.D (rho_pos d) m.p v.1.1)).trans_eq (by norm_num))
    exact mul_le_mul (clip_bound d m (aSpins d F v)) hres (norm_nonneg _) (mul_nonneg (by norm_num) (width_nonneg d))
  exact bounded_lp ((currentWeight_meas d m).comp (aRead_meas d F (retained m))) hbound

private theorem current_l2 (d : ShortOrderedData s n) (m : Mix) (F : Focus)
    (hSq : (∫ v, (pairValue d m.p (current m false) (current m true) (aSpins d F v) -
        anchorPredictor d.D (rho_pos d) m.p v.1.1)^2 ∂ALaw d F) = d.T m.p) :
    √(∫ v, (currentWeight d m (aRead d F (retained m) v))^2 ∂ALaw d F) ≤ 2*d.H*√(d.T m.p) := by
  let _ := anchoredLaw_probability d.D (rho_pos d) F.stem
  let Z (v : AOutcome d F) := pairValue d m.p (current m false) (current m true) (aSpins d F v) -
    anchorPredictor d.D (rho_pos d) m.p v.1.1
  have hI := ((Power.boundedPow ((pair_lp d m.p (current m false) (current m true) F).sub
    (predictor_lp d m.p F)) 2).integrable le_top).const_mul ((2*d.H)^2)
  have h := integral_mono_of_nonneg (μ := ALaw d F)
    (f := fun v => (currentWeight d m (aRead d F (retained m) v))^2)
    (.of_forall fun _ => sq_nonneg _) hI (.of_forall fun v => by
      change (currentWeight d m (aRead d F (retained m) v))^2 ≤ (2*d.H)^2*(Z v)^2
      rw [weight_read,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs _).symm.trans_le (clip_bound d m (aSpins d F v))) 2)
  have h' : (∫ v, (currentWeight d m (aRead d F (retained m) v))^2 ∂ALaw d F) ≤
      ∫ v, (2*d.H)^2*(Z v)^2 ∂ALaw d F := h
  rw [integral_const_mul, show (∫ v, (Z v)^2 ∂ALaw d F) = d.T m.p from hSq] at h'
  exact (Real.sqrt_le_sqrt h').trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity [width_nonneg d])])

private theorem current_approx (d : ShortOrderedData s n) (m : Mix) (t : Level) (F : Focus)
    (hU : √(∫ v, (currentWeight d m (aRead d F (retained m) v))^2 ∂ALaw d F) ≤ 2*d.H*√(d.T m.p))
    (hSq : (∫ v, (pairValue d t (mark m.i false) (mark m.i true) (aSpins d F v) -
        anchorPredictor d.D (rho_pos d) t v.1.1)^2 ∂ALaw d F) = d.T t) :
    |(∫ v, currentWeight d m (aRead d F (retained m) v) *
        pairValue d t (mark m.i false) (mark m.i true) (aSpins d F v) ∂ALaw d F) -
      (∫ v, currentWeight d m (aRead d F (retained m) v) *
        anchorPredictor d.D (rho_pos d) t v.1.1 ∂ALaw d F)| ≤ 2*d.H*√(d.T m.p)*√(d.T t) := by
  let _ := anchoredLaw_probability d.D (rho_pos d) F.stem
  let U (v : AOutcome d F) := currentWeight d m (aRead d F (retained m) v)
  let X (v : AOutcome d F) := pairValue d t (mark m.i false) (mark m.i true) (aSpins d F v)
  let B (v : AOutcome d F) := anchorPredictor d.D (rho_pos d) t v.1.1
  have hu : MemLp U ⊤ (ALaw d F) := current_lp d m F
  have hx : MemLp X ⊤ (ALaw d F) := pair_lp d t _ _ F
  have hb : MemLp B ⊤ (ALaw d F) := predictor_lp d t F
  change |(∫ v, U v * X v ∂ALaw d F) - (∫ v, U v * B v ∂ALaw d F)| ≤ _
  rw [← integral_sub (hu.fun_mul hx |>.integrable le_top) (hu.fun_mul hb |>.integrable le_top)]
  simp_rw [← mul_sub]
  refine (Thermal.abs_product_integral (hu.mono_exponent le_top) ((hx.sub hb).mono_exponent le_top)).trans ?_
  change √(∫ v, (U v)^2 ∂ALaw d F) * √(∫ v, (X v - B v)^2 ∂ALaw d F) ≤ _
  rw [show (∫ v, (X v - B v)^2 ∂ALaw d F) = d.T t from hSq]
  exact mul_le_mul_of_nonneg_right hU (Real.sqrt_nonneg _)

private abbrev gate (m : Mix) (R : Route N) :=
  clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree
private abbrev clocks (m : Mix) (R : Route N) (σ : Times) (t : Level) := Function.update σ (m.slot R) t
private abbrev realized (m : Mix) (R : Route N) (σ : Times) (t : Level) := R.tree.retimeClocks (clocks m R σ t)
private def coefficient (d : ShortOrderedData s n) (m : Mix) (R : Route N) (σ : Times) (t : Level) : ℝ :=
  gate m R * (R.factor (.ofFree d.D.s d.ν) (clocks m R σ t) *
    projectedScalarFactor d.D a b m.i m.j (realized m R σ t))

private theorem charge_product (d : ShortOrderedData s n) (m : Mix) (R : Route N) (σ : Times) (t : Level) :
    d.charge m R (clocks m R σ t) = coefficient d m R σ t * physicalError d m (realized m R σ t) := by
  simp only [ShortOrderedData.charge, Route.panel, coefficient, ShortOrderedData.Mrow,
    mixedRowCharge, mixedProjectedCharge, physicalError]
  ring
private theorem coefficient_allowed (d : ShortOrderedData s n) (m : Mix) (R : Route N) (σ : Times) (t : Level)
    (h : coefficient d m R σ t ≠ 0) : R.allowed (clocks m R σ t) := by
  by_contra ha
  exact h (by simp [coefficient, R.factor_eq, ha])

private theorem coefficient_meas (d : ShortOrderedData s n) (m : Mix) {R : Route N} (hR : R ∈ m.panels)
    (σ : Times) : Measurable (coefficient d m R σ) := by
  let _ : IsFiniteMeasure d.ν := parisiFreeMeasure_finite d.D.profile.val d.D.s
  have h : Admissible (projectedScalarFactor d.D a b m.i m.j) :=
    ⟨fun S => by
      let _ := clockBorel S
      exact (projectedScalarFactor_cont d.D d.f.hc a b m.i m.j S).measurable,
      6, by norm_num, projectedScalarFactor_bound d.D a b m.i m.j⟩
  obtain ⟨C,hC,hb⟩ := h.bdd
  have hReg := Route.regular_panel (CompactWeights.ofFree_bounded d.D.s d.ν)
    (CompactWeights.ofFree_left_measurable d.D.s d.ν) (CompactWeights.ofFree_right_measurable d.D.s d.ν)
    h.scalar_treeMeasurable hC hb hR
  exact (hReg.meas.comp (measurable_update σ)).const_mul _

private theorem coefficient_bound (d : ShortOrderedData s n) (m : Mix) {R : Route N} (hR : R ∈ m.panels)
    (σ : Times) (t : Level) : |coefficient d m R σ t| ≤ 1000000 := by
  let _ : IsFiniteMeasure d.ν := parisiFreeMeasure_finite d.D.profile.val d.D.s
  have hMass : ‖d.D.s‖ + d.ν.real univ = 1 := by
    have hn : 0 ≤ 1 - d.D.s := by linarith [d.D.floorRange.2]
    rw [Real.norm_of_nonneg d.D.floorRange.1.le, measureReal_def,
      show d.ν univ = ENNReal.ofReal (1-d.D.s) from parisiFreeMeasure_univ d.D.profile.val d.D.s,
      ENNReal.toReal_ofReal hn]
    ring
  have hw := CompactWeights.ofFree_bounded d.D.s d.ν
  rw [hMass] at hw
  have hL : m.frame.slots.length = 4 := by
    have h := congrArg List.length m.frame.fresh
    simpa [marks] using h
  have hT : m.frame.tree.size ≤ 9 := by
    have h := congrArg CompactTree.size (frame_chart m 0)
    rw [RightFrame.treeAt, CompactTree.retimeClocks_size] at h
    rw [h]
    cases m.aug <;> norm_num [chart,chartNode,scalarPairTree,twig,CompactTree.size,CompactForest.size]
  have hf : ‖R.factor (.ofFree d.D.s d.ν) (clocks m R σ t)‖ ≤ 19^4 := by
    rw [R.factor_eq]
    split
    · have h := route_coeff_bound hw hR (clocks m R σ t)
      rw [hL] at h
      refine h.trans ?_
      have h' : ((m.frame.tree.size + 2*4 : ℕ) : ℝ) ≤ 17 := by exact_mod_cast (show m.frame.tree.size + 2*4 ≤ 17 by omega)
      apply pow_le_pow_left₀ (by positivity)
      linarith
    · norm_num
  rw [← Real.norm_eq_abs, coefficient, norm_mul, norm_mul]
  calc
    _ ≤ 1*((19:ℝ)^4*6) := mul_le_mul
      (norm_clockGateProduct_le_one (hardClockGate_range _) _ _)
      (mul_le_mul hf (projectedScalarFactor_bound ..) (norm_nonneg _) (by positivity))
      (by positivity) zero_le_one
    _ ≤ _ := by norm_num

private theorem thermal_tail (d : ShortOrderedData s n) (k : ℕ) (hG : d.Good k)
    {p : Level} (hp : d.x.v ≤ cdf d.D p) :
    Integrable (fun t => √(d.T t)) (d.ν.restrict (Ioi p)) ∧
      (∫ t in Ioi p, √(d.T t) ∂d.ν) ≤ d.J k := by
  let _ : IsFiniteMeasure d.ν := parisiFreeMeasure_finite d.D.profile.val d.D.s
  have hi := Energy.integrable_sqrt hG.tail.upper.1 (.of_forall (thermal_nonneg d))
  refine ⟨hi.integrableOn, (setIntegral_mono_set hi.integrableOn (.of_forall fun _ => Real.sqrt_nonneg _)
    (.of_forall fun t ht => hp.trans (Paper.parisiCDF_monotone _ ht.le))).trans hG.tail.upper.2⟩

private theorem fluctuation_joint (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {Ω : Type} [MeasurableSpace Ω] {path : Ω → Sample D} (hm : Measurable path) :
    Measurable (fun z : Level × Ω => Moving.fluctuation D z.1 (path z.2)) := by
  change Measurable (fun z : Level × Ω => centeredSelf D z.1 (path z.2))
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (q : Level) (v : Ω) => centeredSelf D q (path v)) ?_ ?_
  · intro v
    exact Path.centeredSelf_cont D hN ht (path v)
  · intro q
    exact ((measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).sub_const
      (expectedSelfOverlap D q)).comp hm

private theorem predictor_integrable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {μ : Measure Level} [IsFiniteMeasure μ] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {path : Ω → Sample D} (hm : Measurable path) {Z : Ω → ℝ} (hZ : Integrable Z P)
    {c : Level → ℝ} (hc : Measurable c) {C : ℝ} (hC : ∀ t, |c t| ≤ C) :
    Integrable (fun t => c t * (∫ v, Z v * Moving.fluctuation D t (path v) ∂P)) μ := by
  have hi : Integrable (fun z : Level × Ω => Z z.2 * (c z.1 * Moving.fluctuation D z.1 (path z.2)))
      (μ.prod P) := by
    refine (hZ.comp_snd μ).mul_bdd (c := C)
      (((hc.comp measurable_fst).mul (fluctuation_joint D hN ht hm)).aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Moving.fluctuation_bound D _ _)).trans (hC _)
  refine hi.integral_prod_left.congr (.of_forall fun t => ?_)
  change (∫ v, Z v * (c t * Moving.fluctuation D t (path v)) ∂P) =
    c t * (∫ v, Z v * Moving.fluctuation D t (path v) ∂P)
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun v => mul_left_comm _ _ _)

private theorem predictor_price (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {μ : Measure Level} [IsFiniteMeasure μ] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {path : Ω → Sample D} (hp : MeasurePreserving path P (physicalLaw D)) {Z : Ω → ℝ} (hZ : MemLp Z ⊤ P)
    {g : Level → ℝ} (hg : Measurable g) (hb : ∀ t, |g t| ≤ 1) :
    |∫ t, g t * (∫ v, Z v * Moving.fluctuation D t (path v) ∂P) ∂μ| ≤
      √(∫ v, (Z v)^2 ∂P) * √(∫ ω, (∫ t, g t * Moving.fluctuation D t ω ∂μ)^2 ∂Path.law D) := by
  let Y := Moving.signedConditionalOverlap D μ g
  have hY := (Moving.signedConditionalOverlap_mem (ν := μ) hN ht hg hb).comp_measurePreserving hp
  have hm := (Moving.signedConditionalOverlap_measurable (ν := μ) hN ht hg).pow_const 2
  have hNorm : (∫ v, (Y (path v))^2 ∂P) = ∫ ω, (∫ t, g t * Moving.fluctuation D t ω ∂μ)^2 ∂Path.law D := by
    calc
      _ = ∫ ω, (Y ω)^2 ∂physicalLaw D := by
        rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
      _ = _ := (Energy.integral_measure_completion (physicalLaw D) _ hm).symm
  have hswap := integral_weighted_pair_swap_bound (μ := μ) (ν := P) g Z
    (fun t v => Moving.fluctuation D t (path v)) hg (hZ.integrable le_top)
    (fluctuation_joint D hN ht hp.measurable) (fun t => (Real.norm_eq_abs _).trans_le (hb t))
    (fun t v => (Real.norm_eq_abs _).trans_le (Moving.fluctuation_bound D t (path v)))
  change _ = ∫ v, Z v * Y (path v) ∂P at hswap
  rw [hswap]
  have hProd := Thermal.abs_product_integral (hZ.mono_exponent le_top) (hY.mono_exponent le_top)
  change _ ≤ √(∫ v, (Z v)^2 ∂P)*√(∫ v, (Y (path v))^2 ∂P) at hProd
  rwa [hNorm] at hProd

private theorem price_track (d : ShortOrderedData s n) (k : ℕ) (hG : d.Good k)
    {p : Level} (hp : d.x.v ≤ cdf d.D p) {c F : Level → ℝ}
    (hcm : Measurable c) (hcb : ∀ t, |c t| ≤ 1000000) (hF : Integrable F d.ν)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {path : Ω → Sample d.D}
    (hpath : MeasurePreserving path P (physicalLaw d.D)) {Z : Ω → ℝ} (hZ : MemLp Z ⊤ P)
    (hsq : √(∫ v, (Z v)^2 ∂P) ≤ 2*d.H*√(d.T p))
    (hE : ∀ t ∈ Ioi p, |F t - c t*(∫ v,Z v*Moving.fluctuation d.D t (path v) ∂P)| ≤
      |c t| * (2*d.H*√(d.T p))*√(d.T t)) :
    ∃ g : Level → ℝ, Measurable g ∧ (∀ t, |g t| ≤ 1) ∧
      |∫ t in Ioi p, F t ∂d.ν| ≤ 2000000*d.H*√(d.T p)*(d.J k+d.lateNorm g p) := by
  let _ : IsFiniteMeasure d.ν := parisiFreeMeasure_finite d.D.profile.val d.D.s
  let μ := d.ν.restrict (Ioi p)
  let g (t : Level) := c t / 1000000
  have hgm : Measurable g := hcm.div_const _
  have hgb (t : Level) : |g t| ≤ 1 := by
    rw [show g t = c t / 1000000 from rfl, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1000000)]
    exact (div_le_one (by norm_num)).mpr (hcb t)
  refine ⟨g,hgm,hgb,?_⟩
  let B (t : Level) := ∫ v, Z v * Moving.fluctuation d.D t (path v) ∂P
  have hN := hG.geom.trial.1
  have ht := rho_pos d
  have hci : Integrable (fun t => c t * B t) μ :=
    predictor_integrable d.D hN ht hpath.measurable (hZ.integrable le_top) hcm hcb
  have hPrice : |∫ t, c t * B t ∂μ| ≤ 1000000*(2*d.H*√(d.T p))*d.lateNorm g p := by
    have he (t : Level) : c t = 1000000*g t := by unfold g; ring
    have hh (t : Level) : c t * B t = 1000000*(g t * B t) := by rw [he t, mul_assoc]
    rw [show (fun t => c t * B t) = (fun t => 1000000*(g t*B t)) from funext hh,
      integral_const_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1000000), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hBound := predictor_price d.D hN ht (μ := μ) hpath hZ hgm hgb
    exact hBound.trans (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _))
  have htail := thermal_tail d k hG hp
  have he : 0 ≤ 2*d.H*√(d.T p) := by positivity [width_nonneg d]
  have herr : |(∫ t, F t ∂μ) - ∫ t, c t * B t ∂μ| ≤ 1000000*(2*d.H*√(d.T p))*d.J k := by
    rw [← integral_sub hF.integrableOn hci]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae
      (hF.integrableOn.sub hci).abs (htail.1.const_mul (1000000*(2*d.H*√(d.T p)))) ?_).trans ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := d.ν)] with t ht
      exact (hE t ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hcb t) he) (Real.sqrt_nonneg _))
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left htail.2 (by positivity)
  have htri : |∫ t, F t ∂μ| ≤ |(∫ t, F t ∂μ) - ∫ t, c t * B t ∂μ| + |∫ t, c t * B t ∂μ| := by
    have h := abs_add_le ((∫ t, F t ∂μ) - ∫ t, c t * B t ∂μ) (∫ t, c t * B t ∂μ)
    rwa [sub_add_cancel] at h
  exact htri.trans ((add_le_add herr hPrice).trans_eq (by ring))
private structure RouteLayout (m : Mix) (R : Route N) where
  C : CurrentFork m R
  P : Fork R.tree C.slot
  L : Fork R.tree (m.slot R)
  names : R.tree.labels.Nodup
  mem : ∀ z ∈ observed m, z ∈ R.tree.labels
  anchor : (.inl a : N) ∈ forestLabels P.forest
  exterior : ∀ u, side u ∉ forestLabels P.forest
  atCurrent : ∀ u, current m u ∈ forestLabels P.forest
  atLater : ∀ u, mark m.i u ∈ forestLabels L.forest
  sepCurrent : separatedAtFork (current m false) (current m true) P.forest
  sepLater : separatedAtFork (mark m.i false) (mark m.i true) L.forest

private theorem route_layout (m : Mix) {R : Route N} (hR : R ∈ m.panels) (hv : m.slot R ∈ R.freeSlots)
    (hq : 0 < m.q) (hqp : m.q < m.p) (hp : m.p < 1) (hg : gate m R ≠ 0) : Nonempty (RouteLayout m R) := by
  obtain ⟨C⟩ := make_current_fork m R hR hq hqp hp hg
  have hf := route_unique_clocks m.frame.unused hR (frame_distinct m hq hqp)
  obtain ⟨P⟩ := has_fork hf ((route_has_slot hR C.slot).mpr (Or.inr C.at_base))
  obtain ⟨L⟩ := has_fork hf ((route_has_slot hR (m.slot R)).mpr (Or.inl hv))
  obtain ⟨hn,hm⟩ := route_label_facts m R hR
  have hCur (u : Bool) := hm _ (current_observed m u)
  have hp' := fork_pair P C.top hn (hCur false) (hCur true) C.split
  have ht' := fork_pair L (lt_of_le_of_ne (m.slot R).property.2 (free_not_base m hR hv).2.2)
    hn (hm _ (mark_observed m false)) (hm _ (mark_observed m true)) rfl
  exact ⟨⟨C,P,L,hn,hm,((P.tree_eq ▸ C.anchor).in_fork P.stem).mpr trivial,
    fun u hu => ((P.tree_eq ▸ C.sides u).in_fork P.stem).mp hu,
    fun u => Bool.rec hp'.1 hp'.2.1 u, fun u => Bool.rec ht'.1 ht'.2.1 u,
    hp'.2.2,ht'.2.2⟩⟩

private theorem clock_top (m : Mix) {R : Route N} (hR : R ∈ m.panels) (hv : m.slot R ∈ R.freeSlots)
    {σ : Times} (hσ : m.fixed R σ) (t : Level) : clocks m R σ t 1 = 1 :=
  (frozen_clock m hv hσ t _ (fun h => (free_not_base m hR h).2.2 rfl)).trans (frame_top m m.p)
private theorem clock_current (m : Mix) {R : Route N} (hR : R ∈ m.panels) (hv : m.slot R ∈ R.freeSlots)
    {σ : Times} (hσ : m.fixed R σ) (A : RouteLayout m R) (t : Level) : clocks m R σ t A.C.slot = m.p :=
  (frozen_clock m hv hσ t _ (fun h => (free_not_base m hR h).2.1 A.C.at_base)).trans A.C.clock

private abbrev currentStem {m : Mix} {R : Route N} (A : RouteLayout m R) (τ : Times) := A.P.stem.retimeClocks τ
private abbrev currentForest {m : Mix} {R : Route N} (A : RouteLayout m R) (τ : Times) := A.P.forest.retimeClocks τ

private theorem current_tree (m : Mix) {R : Route N} (hR : R ∈ m.panels) (hv : m.slot R ∈ R.freeSlots)
    {σ : Times} (hσ : m.fixed R σ) (A : RouteLayout m R) (t : Level) :
    let τ := clocks m R σ t
    realized m R σ t = (currentStem A τ).plug (.fork m.p (currentForest A τ)) := by
  intro τ
  exact (fork_retime A.P τ).trans
    (congrArg (fun q => (currentStem A τ).plug (.fork q (currentForest A τ))) (clock_current m hR hv hσ A t))

set_option maxHeartbeats 600000 in
private theorem current_payoff (d : ShortOrderedData s n) (m : Mix) {R : Route N}
    (hR : R ∈ m.panels) (hv : m.slot R ∈ R.freeSlots) {σ : Times} (hσ : m.fixed R σ)
    (A : RouteLayout m R) (t : Level) (ho : (realized m R σ t).forward 0) :
    let τ := clocks m R σ t
    let S := currentStem A τ
    let P := currentForest A τ
    physicalError d m (realized m R σ t) =
      ∫ v, forkPayoff d m t (fRead d S m.p P (observed m) v) ∂FLaw d S m.p P := by
  intro τ S P
  let U := realized m R σ t
  have hU : U = S.plug (.fork m.p P) := current_tree m hR hv hσ A t
  have hn : U.labels.Nodup := by simpa only [U,CompactTree.retime_labels] using A.names
  have hM (z : N) (hz : z ∈ observed m) : z ∈ U.labels := by
    simpa only [U,CompactTree.retime_labels] using A.mem z hz
  have ha : (.inl a : N) ∈ forestLabels P := by simpa only [P,CompactForest.retime_labels] using A.anchor
  obtain ⟨F,hF,_,_,_⟩ := U.focus_of_nodup (.inl a) hn (hU.symm ▸ S.mem_plug (.fork m.p P) ha)
  have htop := clock_top m hR hv hσ t
  have hnoshare (x y : N) {z : Level} (hz : z ≠ 1) (he : R.tree.sharedLevel x y = z) :
      ¬ U.shareLeaf x y := by
    rw [CompactTree.retime_shareLeaf]
    intro hs
    exact hz (he.symm.trans (R.tree.sharedLevel_eq_one_of_share _ _ A.names hs))
  have hJ (hb : m.aug = false) : R.tree.sharedLevel (mark m.j false) (mark m.j true) = A.C.slot := by
    simpa only [current,hb,Bool.false_eq_true,ite_false] using A.C.split
  rw [physical_read d m t U ho hn hM hF (hnoshare _ _ (free_not_base m hR hv).2.2 rfl)
    ((CompactTree.retime_sharedLevel τ htop _ _ R.tree).trans (Function.update_self ..))
    (fun h => hnoshare _ _ A.C.top.ne (hJ h)) (fun h => (CompactTree.retime_sharedLevel τ htop _ _ R.tree).trans
      ((congrArg τ (hJ h)).trans (clock_current m hR hv hσ A t)))]
  exact (fork_read_to_anchor d m t S P ha (hU ▸ hF) (hU ▸ ho) (hU ▸ hn) (hU ▸ hM)).symm

private theorem zero_price (d : ShortOrderedData s n) (k : ℕ) (hG : d.Good k) (m : Mix)
    (hp : d.x.v ≤ cdf d.D m.p) (F : Level → ℝ) (h0 : ∀ t ∈ Ioi m.p, F t = 0) :
    ∃ g : Level → ℝ, Measurable g ∧ (∀ t, |g t| ≤ 1) ∧
      |∫ t in Ioi m.p, F t ∂d.ν| ≤ 2000000*d.H*√(d.T m.p)*(d.J k+d.lateNorm g m.p) := by
  have hJ := (integral_nonneg fun _ => Real.sqrt_nonneg _).trans (thermal_tail d k hG hp).2
  refine ⟨fun _ => 0,measurable_const,by simp,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi h0, integral_zero, abs_zero]
  positivity [width_nonneg d]

set_option maxHeartbeats 1000000 in
private theorem slot_signed (d : ShortOrderedData s n) (k : ℕ) (hG : d.Good k) (m : Mix)
    (hLocal : d.Local k m.q m.p) {R : Route N} (hR : R ∈ m.panels) (hv : m.slot R ∈ R.freeSlots)
    {σ : Times} (hσ : m.fixed R σ) :
    let F := fun t => d.charge m R (clocks m R σ t)
    ∃ g : Level → ℝ, Measurable g ∧ (∀ t, |g t| ≤ 1) ∧
      |∫ t in Ioi m.p, F t ∂d.ν| ≤ 2000000*d.H*√(d.T m.p)*(d.J k+d.lateNorm g m.p) := by
  intro F
  let c := coefficient d m R σ
  obtain ⟨hq,hqp,hp₁⟩ := local_levels hLocal
  have hp := hLocal.rank.trans (Paper.parisiCDF_monotone _ hqp.le)
  have hProd (t : Level) : F t = c t * physicalError d m (realized m R σ t) := charge_product d m R σ t
  by_cases h : ∃ t ∈ Ioi m.p, c t ≠ 0
  swap
  · push Not at h
    exact zero_price d k hG m hp F (fun t ht => by rw [hProd,h t ht,zero_mul])
  obtain ⟨t₀,ht₀,hc₀⟩ := h
  have hg : gate m R ≠ 0 := fun hh => hc₀ (by simp [c,coefficient,hh])
  obtain ⟨A⟩ := route_layout m hR hv hq hqp hp₁ hg
  have hFor (t : Level) (hc : c t ≠ 0) : (realized m R σ t).forward 0 :=
    frozen_forward m hR hv hσ t hqp.le (coefficient_allowed d m R σ t hc)
  have hPay (t : Level) (hc : c t ≠ 0) := current_payoff d m hR hv hσ A t (hFor t hc)
  by_cases hI : ∃ u, mark m.i u ∈ forestLabels A.P.forest
  swap
  · push Not at hI
    apply zero_price d k hG m hp F
    intro t _
    rw [hProd]
    by_cases hw : c t = 0
    · rw [hw,zero_mul]
    · rw [hPay t hw]
      let τ := clocks m R σ t
      have hU := current_tree m hR hv hσ A t
      have hn : (realized m R σ t).labels.Nodup := by simpa only [CompactTree.retime_labels] using A.names
      have hM (z : N) (hz : z ∈ observed m) : z ∈ (realized m R σ t).labels := by
        simpa only [CompactTree.retime_labels] using A.mem z hz
      have he := forkPayoff_exterior d m t (currentStem A τ) (currentForest A τ)
        (hU ▸ hFor t hw) (hU ▸ hn) (hU ▸ hM)
        (fun u => by simpa only [CompactForest.retime_labels] using A.atCurrent u)
        (separated_retime _ _ A.sepCurrent) (fun u => by
          simpa only [CompactForest.retime_labels] using And.intro (A.exterior u) (hI u))
      rw [he,mul_zero]
  have hτ₀ : clocks m R σ t₀ A.C.slot < clocks m R σ t₀ (m.slot R) := by
    rw [clock_current m hR hv hσ A t₀,
      show clocks m R σ t₀ (m.slot R) = t₀ from Function.update_self ..]
    exact ht₀
  obtain ⟨x,J,hxL,hxP,hJ,hTrim⟩ := fixed_anchor m A.C A.P A.L A.names
    (clock_top m hR hv hσ t₀) (hFor t₀ hc₀) hτ₀ hI A.atLater
  have hxT := fork_label A.L hxL
  have htrim := CompactTree.trim_preserves _ A.names hTrim
  obtain ⟨E,hEf,_,_,_⟩ := (J.retimeClocks σ).focus_of_nodup x
    (by simpa only [CompactTree.retime_labels] using htrim.1)
    (by simpa only [CompactTree.retime_labels] using htrim.2 x hxT (Or.inr rfl))
  have hTransfer (t : Level) (hc : c t ≠ 0) {V : Focus} (hV : (realized m R σ t).focus x = some V) :
      (ALaw d V).map (aRead d V (retained m)) = (ALaw d E).map (aRead d E (retained m)) := by
    have hMT (z : N) (hz : z ∈ retained m) := A.mem z (retained_observed hz)
    exact trim_read_law d R.tree J σ (m.slot R) t _ hxT (Or.inr rfl) A.names hTrim hJ
      (hFor t hc) hV hEf htrim.1 (retained m) (fun _ hz => Or.inl hz) hMT
      (fun z hz => htrim.2 z (hMT z hz) (Or.inl hz))
  have hFocus (t : Level) : ∃ V, (realized m R σ t).focus x = some V := by
    obtain ⟨V,hV,_,_,_⟩ := (realized m R σ t).focus_of_nodup x
      (by simpa only [CompactTree.retime_labels] using A.names)
      (by simpa only [CompactTree.retime_labels] using hxT)
    exact ⟨V,hV⟩
  let Z (v : AOutcome d E) := currentWeight d m (aRead d E (retained m) v)
  let path (v : AOutcome d E) : Sample d.D := standardSKMarkedCompression v.1
  let _ := anchoredLaw_probability d.D (rho_pos d) E.stem
  have hSq : √(∫ v, (Z v)^2 ∂ALaw d E) ≤ 2*d.H*√(d.T m.p) := by
    obtain ⟨V,hV⟩ := hFocus t₀
    let τ := clocks m R σ t₀
    have hut := current_tree m hR hv hσ A t₀
    have hM (z : N) (hz : z ∈ retained m) : z ∈ (realized m R σ t₀).labels := by
      simpa only [CompactTree.retime_labels] using A.mem z (retained_observed hz)
    have hn : (realized m R σ t₀).labels.Nodup := by simpa only [CompactTree.retime_labels] using A.names
    have hcs := residual_square d m.p (currentStem A τ) (currentForest A τ)
      (by simpa only [CompactForest.retime_labels] using hxP) (hut ▸ hV) (hut ▸ hFor t₀ hc₀)
      (hut ▸ hn) (retained m) (hut ▸ hM) (current_retained m false) (current_retained m true)
      (by simpa only [CompactForest.retime_labels] using A.atCurrent false)
      (by simpa only [CompactForest.retime_labels] using A.atCurrent true) (separated_retime _ _ A.sepCurrent)
    have he := integral_of_same_map (aRead_meas d V (retained m)) (aRead_meas d E (retained m))
      (hTransfer t₀ hc₀ hV) (fun w => (currentWeight d m w)^2) ((currentWeight_meas d m).pow_const 2)
    rw [show (∫ v,(Z v)^2 ∂ALaw d E) = _ from he.symm]
    exact current_l2 d m V hcs
  apply price_track d k hG hp (c := c) (F := F) (path := path) (Z := Z) (coefficient_meas d m hR σ) (coefficient_bound d m hR σ)
    (mix_slot_integrable d m R hR σ) (anchoredLaw_path_preserving d.D (rho_pos d) E.stem)
    (current_lp d m E) hSq
  intro t _
  rw [hProd]
  by_cases hc : c t = 0
  · simp [hc]
  obtain ⟨V,hV⟩ := hFocus t
  let τ := clocks m R σ t
  have hut := current_tree m hR hv hσ A t
  have hvT : realized m R σ t = (A.L.stem.retimeClocks τ).plug (.fork t (A.L.forest.retimeClocks τ)) := by
    exact (fork_retime A.L τ).trans
      (congrArg (fun q => (A.L.stem.retimeClocks τ).plug (.fork q (A.L.forest.retimeClocks τ)))
        (Function.update_self ..))
  have hn : (realized m R σ t).labels.Nodup := by simpa only [CompactTree.retime_labels] using A.names
  have hm (z : N) (hz : z ∈ observed m) : z ∈ (realized m R σ t).labels := by
    simpa only [CompactTree.retime_labels] using A.mem z hz
  have hMain := fork_read_to_anchor d m t (currentStem A τ) (currentForest A τ)
    (by simpa only [CompactForest.retime_labels] using hxP) (hut ▸ hV) (hut ▸ hFor t hc) (hut ▸ hn) (hut ▸ hm)
  have hLate := residual_square d t (A.L.stem.retimeClocks τ) (A.L.forest.retimeClocks τ)
    (by simpa only [CompactForest.retime_labels] using hxL) (hvT ▸ hV) (hvT ▸ hFor t hc) (hvT ▸ hn)
    (observed m) (hvT ▸ hm) (mark_observed m false) (mark_observed m true)
    (by simpa only [CompactForest.retime_labels] using A.atLater false)
    (by simpa only [CompactForest.retime_labels] using A.atLater true) (separated_retime _ _ A.sepLater)
  have hmap := hTransfer t hc hV
  have hsq_eq := integral_of_same_map (aRead_meas d V (retained m)) (aRead_meas d E (retained m)) hmap
    (fun w => (currentWeight d m w)^2) ((currentWeight_meas d m).pow_const 2)
  have hPred : (∫ v, Z v * Moving.fluctuation d.D t (path v) ∂ALaw d E) =
      ∫ v, currentWeight d m (aRead d V (retained m) v) * anchorPredictor d.D (rho_pos d) t v.1.1 ∂ALaw d V := by
    calc
      _ = ∫ v, Z v * anchorPredictor d.D (rho_pos d) t v.1.1 ∂ALaw d E := by
        apply integral_congr_ae
        filter_upwards [anchoredPredictor_eq_path d.D (rho_pos d) t E.stem] with v hv
        exact congrArg (Z v * ·) hv.symm
      _ = _ := (integral_of_same_map (aRead_meas d V (retained m)) (aRead_meas d E (retained m)) hmap
        (fun w => currentWeight d m w * anchorPredictor d.D (rho_pos d) t w.1)
        ((currentWeight_meas d m).mul ((anchorPredictor_measurable d.D (rho_pos d) t).comp measurable_fst))).symm
  rw [hPay t hc, hMain, hPred, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (current_approx d m t V (hsq_eq ▸ hSq) hLate) (abs_nonneg _)

public theorem ShortOrderedLateMix : SKSharp.ShortOrderedLateMixStatement := by
  unfold ShortOrderedLateMixStatement ShortOrderedAlong
  intro s
  filter_upwards [eventually_ge_atTop (2000000 : ℕ)] with k hk
  apply Filter.Eventually.of_forall
  intro n d _ hG m hLocal R hR hv σ hσ
  refine ⟨mix_slot_integrable d m R hR σ,?_⟩
  obtain ⟨g,hm,hg,hB⟩ := slot_signed d k hG m hLocal hR hv hσ
  refine ⟨g,hm,hg,hB.trans ?_⟩
  have hpq := (local_levels hLocal).2.1
  have hrank := hLocal.rank.trans (Paper.parisiCDF_monotone _ hpq.le)
  have hJ := (integral_nonneg fun _ => Real.sqrt_nonneg _).trans (thermal_tail d k hG hrank).2
  have hk' : (2000000 : ℝ) ≤ k := by exact_mod_cast hk
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk' (width_nonneg d)) (Real.sqrt_nonneg _))
    (add_nonneg hJ (Real.sqrt_nonneg _))

end
end SKSharp.Short.Proofs
