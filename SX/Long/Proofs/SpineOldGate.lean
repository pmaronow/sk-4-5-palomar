module
public import SX.Long.Statements.SpineThermal
import PlacementWindow
import HeatSharedChild
import HeatSlotGeometry
import KSitesMovingGeometry
import KSitesSpineProjection
import UQScalarSingleton
import SitesPrices

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set SKUpper Multiset QuantitativeFollowup
open scoped Classical
open Heat Heat.CompactTree Heat.MarkedNames Heat.Placement Heat.Sites
open SKSharp.Long.Spine
open Scalar UpperFlank Cavity Thermal Paper QuantitativePaper FRSB

noncomputable section

private abbrev currentLeft : N := .inl (none, false)
private abbrev currentRight : N := .inl (none, true)
private abbrev sideLeft : N := .inl (some 0, false)
private abbrev sideRight : N := .inl (some 0, true)

private lemma initial_eq : SKSharp.Long.Spine.initial =
    .fork (stamp 0) (.cons (twig sideLeft) (.cons (twig sideRight)
      (.cons (.fork (stamp 1) (.cons (twig currentLeft) (.cons (twig currentRight) .nil))) .nil))) := rfl

private lemma stamp_eq_iff {i j : Fin 6} : stamp i = stamp j ↔ i = j := by
  constructor
  · intro h
    have h' : ((i.val : ℝ) + 1) / 8 = ((j.val : ℝ) + 1) / 8 := congrArg Subtype.val h
    have he : (i.val : ℝ) = j.val := by linarith
    exact Fin.ext (by exact_mod_cast he)
  · rintro rfl
    rfl

private lemma stamp_pos (j : Fin 6) : 0 < stamp j := by
  change (0 : ℝ) < ((j.val : ℝ) + 1) / 8
  positivity

private lemma stamp_lt_one (j : Fin 6) : stamp j < 1 := by
  change ((j.val : ℝ) + 1) / 8 < 1
  have h : (j.val : ℝ) < 6 := by exact_mod_cast j.isLt
  linarith

private lemma initial_nodes : SKSharp.Long.Spine.initial.forkNodes = {stamp 0, stamp 1} := by
  simp [initial_eq, forkNodes, forestForkNodes, twig]

private lemma unused_initial : Unused 0 SKSharp.Long.Spine.initial insertions := by
  refine ⟨by simp [insertions, stamp_eq_iff], fun z hz => ?_⟩
  simp only [insertions, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    exact ⟨ne_of_gt (stamp_pos _), by simp [initial_nodes, stamp_eq_iff]⟩

private lemma route_clocks_nodup {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) :
    (r.tree.windowForks univ).Nodup := by
  apply route_unique_clocks unused_initial hr
  simp [initial_eq, windowForks, CompactForest.windowForks, twig, stamp_eq_iff]

private def names : List N :=
  [mark 0 false, mark 0 true, mark 1 false, mark 1 true,
    sideLeft, sideRight, currentLeft, currentRight]

private lemma route_labels {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) :
    r.tree.labels = (names : Multiset N) := by
  rw [route_names hr]
  rfl

private lemma names_nodup : names.Nodup := by decide

private lemma route_nodup {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) :
    r.tree.labels.Nodup := by
  rw [route_labels hr]
  exact Multiset.coe_nodup.mpr names_nodup

private lemma panel_route {r : Rte} (hr : r ∈ panels) : r ∈ routes 0 insertions SKSharp.Long.Spine.initial :=
  (List.mem_filter.mp hr).1

private lemma panel_live {r : Rte} (hr : r ∈ panels) : live r :=
  of_decide_eq_true (List.mem_filter.mp hr).2

private lemma panel_retained {r : Rte} (hr : r ∈ panels) :
    r.tree.sharedLevel (mark 1 false) (mark 1 true) = stamp 1 := by
  have he := (panel_live hr).2
  simp only [clockGateProduct, mixedSplitGates, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, clockGateFactor, hardClockGate,
    ite_true] at he
  by_contra h
  simp [h] at he

mutual
  private theorem step_shared {X : Type} {z x y : X} {u a : Level} {T : CompactTree X}
      {s : Step (CompactTree X)} (hs : s ∈ steps z u a T) (hx : x ≠ z) (hy : y ≠ z)
      (hX : x ∈ T.labels) (hY : y ∈ T.labels) :
      s.result.sharedLevel x y = T.sharedLevel x y := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · rfl
      · simp only [branchAt, twig, sharedLevel, sharedLevelForest, labels] at hX hY ⊢
        simp [hX, hY]
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · exact forest_step_shared hd hx hy
      · simp [sharedLevel, sharedLevelForest, twig, labels, hx]
      · simp only [branchAt, twig, sharedLevel, sharedLevelForest, labels] at hX hY ⊢
        simp [hX, hY]
  termination_by structural T

  private theorem forest_step_shared {X : Type} {z x y : X} {u a p : Level}
      {cs : CompactForest X} {s : Step (CompactForest X)} (hs : s ∈ forestSteps z u a cs)
      (hx : x ≠ z) (hy : y ≠ z) :
      sharedLevelForest x y p s.result = sharedLevelForest x y p cs := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T ts =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · simp only [Step.map, sharedLevelForest, step_names z u a T hd, Multiset.mem_cons,
          hx, hy, false_or]
        split_ifs with h
        · exact step_shared hd hx hy h.1 h.2
        · rfl
      · simp only [Step.map, sharedLevelForest, forest_step_shared (p := p) hd hx hy]
  termination_by structural cs
end

private lemma route_shared {X : Type} {a : Level} {l : List (X × Level)} {T : CompactTree X}
    {r : Route X} (hr : r ∈ routes a l T) {x y : X} (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hf : ∀ z ∈ l, x ≠ z.1 ∧ y ≠ z.1) : r.tree.sharedLevel x y = T.sharedLevel x y := by
  induction l generalizing T r with
  | nil =>
    simp only [routes, List.mem_singleton] at hr
    subst r
    rfl
  | cons z l ih =>
    obtain ⟨z, u⟩ := z
    rw [routes] at hr
    obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have hm := step_names z u a T hs
    have h := hf (z, u) List.mem_cons_self
    exact (ih (r := v) hv (hm.symm ▸ Multiset.mem_cons_of_mem hx) (hm.symm ▸ Multiset.mem_cons_of_mem hy)
      (fun t ht => hf t (List.mem_cons_of_mem _ ht))).trans (step_shared hs h.1 h.2 hx hy)

private lemma original_split {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) (o p : O)
    (ho : Sum.inl o ∈ SKSharp.Long.Spine.initial.labels) (hp : Sum.inl p ∈ SKSharp.Long.Spine.initial.labels) :
    r.tree.sharedLevel (.inl o) (.inl p) = SKSharp.Long.Spine.initial.sharedLevel (.inl o) (.inl p) := by
  apply route_shared hr ho hp
  intro z hz
  simp only [insertions, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp [mark]

private lemma original_left {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) :
    r.tree.sharedLevel currentLeft currentRight = stamp 1 := by
  rw [original_split hr (none, false) (none, true)]
  all_goals simp [initial_eq, twig, labels, forestLabels, sharedLevel, sharedLevelForest]

private lemma original_sides {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) (b : Bool) :
    r.tree.sharedLevel (.inl (some 0, b)) currentLeft = stamp 0 := by
  cases b <;> rw [original_split hr] <;>
    simp [initial_eq, twig, labels, forestLabels, sharedLevel, sharedLevelForest]

mutual
  private theorem step_reduced {X : Type} {z : X} {u a : Level} {T : CompactTree X}
      {s : Step (CompactTree X)} (hs : s ∈ steps z u a T) (hT : T.Reduced) : s.result.Reduced := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> simp_all [Reduced, ReducedForest, twig, branchAt, CompactForest.length]
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      have hlen : 2 ≤ cs.length := hT.1
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · obtain ⟨hred, hl⟩ := forest_step_reduced hd hT.2
        exact ⟨hl ▸ hlen, hred⟩
      · exact ⟨by simp [CompactForest.length]; omega, by simp [ReducedForest, Reduced, twig, hT.2]⟩
      · exact ⟨le_rfl, hT, by simp [ReducedForest, Reduced, twig]⟩
  termination_by structural T

  private theorem forest_step_reduced {X : Type} {z : X} {u a : Level} {cs : CompactForest X}
      {s : Step (CompactForest X)} (hs : s ∈ forestSteps z u a cs) (hc : ReducedForest cs) :
      ReducedForest s.result ∧ s.result.length = cs.length := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T ts =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · exact ⟨⟨step_reduced hd hc.1, hc.2⟩, rfl⟩
      · obtain ⟨hred, hlen⟩ := forest_step_reduced hd hc.2
        exact ⟨⟨hc.1, hred⟩, congrArg (1 + ·) hlen⟩
  termination_by structural cs
end

private lemma route_reduced {X : Type} {a : Level} {l : List (X × Level)}
    {T : CompactTree X} {r : Route X} (hr : r ∈ routes a l T) (hT : T.Reduced) : r.tree.Reduced := by
  induction l generalizing T r with
  | nil =>
    simp only [routes, List.mem_singleton] at hr
    subst r
    exact hT
  | cons z l ih =>
    obtain ⟨z, u⟩ := z
    rw [routes] at hr
    obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact ih (r := v) hv (step_reduced hs hT)

private lemma root_of_all_labels {X : Type} (S : Heat.Spine X) (T : CompactTree X)
    (hred : (S.plug T).Reduced) (hn : (S.plug T).labels.Nodup)
    (hAll : ∀ x ∈ (S.plug T).labels, x ∈ T.labels) : S = .hole := by
  cases S with
  | hole => rfl
  | fork p L S R =>
    have he : (Heat.Spine.fork p L S R).labels = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro x hx
      have hD := (Multiset.nodup_add.mp ((Heat.Spine.plug_labels ..) ▸ hn)).2.2
      have hxt := hAll x (by rw [Heat.Spine.plug_labels]; exact Multiset.mem_add.mpr (.inl hx))
      exact Multiset.disjoint_left.mp hD hx hxt
    have hd : L.length + (R.length + 1) ≤ 1 := by
      have hzero : forestLabels L + S.labels + forestLabels R = 0 := he
      have hh := congrArg Multiset.card hzero
      simp only [Multiset.card_add, Multiset.card_zero] at hh
      have hL : ReducedForest L := by
        exact ((Heat.reducedForest_append_iff L (.cons (S.plug T) R)).mp hred.2).1
      have hR : ReducedForest R := by
        exact ((Heat.reducedForest_append_iff L (.cons (S.plug T) R)).mp hred.2).2.2
      have hL' := reducedForest_length_le_card hL
      have hR' := reducedForest_length_le_card hR
      omega
    have hlen := hred.1
    change 2 ≤ (L.append (.cons (S.plug T) R)).length at hlen
    rw [Heat.Spine.length_append, CompactForest.length] at hlen
    omega

private lemma child_with_split {X : Type} {q p : Level} {cs : CompactForest X} {x y : X}
    (hn : (forestLabels cs).Nodup) (hpq : p ≠ q) (hp1 : p ≠ 1)
    (hp : (CompactTree.fork q cs).sharedLevel x y = p) :
    ∃ U ∈ cs.trees, x ∈ U.labels ∧ y ∈ U.labels ∧ p ∈ U.forkNodes := by
  by_contra! h
  apply hpq
  rw [← hp]
  apply CompactForest.noSameChild_level
  intro U hU hxy
  have hl : U.sharedLevel x y = p := (CompactForest.sameChild_level hn q hU hxy.1 hxy.2).symm.trans hp
  exact h U hU hxy.1 hxy.2 (hl ▸ (U.sharedLevel_cases x y).resolve_left (hl.symm ▸ hp1))

private lemma child_window_mem {X : Type} {cs : CompactForest X} {U : CompactTree X}
    (hU : U ∈ cs.trees) {p : Level} {J : Set Level} (h : p ∈ U.windowForks J) :
    p ∈ cs.windowForks J := by
  obtain ⟨L, R, e⟩ := CompactForest.locate_tree U cs hU
  rw [e, CompactForest.windowForks_append, CompactForest.windowForks]
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl h)))

private lemma unique_child_clock {X : Type} (cs : CompactForest X) (p : Level)
    (hn : (cs.windowForks univ).Nodup) {U V : CompactTree X} (hu : U ∈ cs.trees) (hv : V ∈ cs.trees)
    (hU : p ∈ U.forkNodes) (hV : p ∈ V.forkNodes) : U = V := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact False.elim (List.not_mem_nil hu)
  | cons T ts _ ih =>
    change U ∈ T :: ts.trees at hu
    change V ∈ T :: ts.trees at hv
    obtain ⟨_, hn', hd⟩ := Multiset.nodup_add.mp hn
    have hT {W : CompactTree X} (hw : W ∈ ts.trees) (hp : p ∈ W.forkNodes) : p ∉ T.windowForks univ :=
      fun ht => Multiset.disjoint_left.mp hd ht (child_window_mem hw
        ((W.mem_windowForks univ p).mpr ⟨mem_univ _, hp⟩))
    rcases List.mem_cons.mp hu with hu | hu <;> rcases List.mem_cons.mp hv with hv | hv
    · exact hu.trans hv.symm
    · exact False.elim (hT hv hV ((T.mem_windowForks univ p).mpr ⟨mem_univ _, hu ▸ hU⟩))
    · exact False.elim (hT hu hU ((T.mem_windowForks univ p).mpr ⟨mem_univ _, hv ▸ hV⟩))
    · exact ih hn' hu hv

private lemma outside_slot {X : Type} (S : Heat.Spine X) (T : CompactTree X) {p : Level}
    (hT : p ∈ T.forkNodes) (h : (S.plug T).windowForks {p} = p ::ₘ 0) :
    S.avoidsWindow {p} := by
  induction S with
  | hole => trivial
  | fork a L S R ih =>
    have hm : p ∈ (S.plug T).windowForks {p} := ((S.plug T).mem_windowForks _ _).mpr
      ⟨mem_singleton _, CompactTree.plug_forkNodes S T hT⟩
    have hc := Multiset.card_pos.mpr (fun he => Multiset.notMem_zero p (he ▸ hm))
    have ha : a ∉ ({p} : Set Level) := by
      intro ha
      have hd := congrArg Multiset.card h
      simp only [Heat.Spine.plug, windowForks, ha, ite_true, CompactForest.windowForks_append,
        CompactForest.windowForks, Multiset.card_cons, Multiset.card_add, Multiset.card_zero] at hd
      omega
    simp only [Heat.Spine.plug, windowForks, ha, ite_false, CompactForest.windowForks_append,
      CompactForest.windowForks] at h
    have hd := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at hd
    have hL : L.windowForks {p} = 0 := Multiset.card_eq_zero.mp (by omega)
    have hR : R.windowForks {p} = 0 := Multiset.card_eq_zero.mp (by omega)
    exact ⟨ha, hL, ih (by simpa only [hL, hR, zero_add, add_zero] using h), hR⟩

private lemma old_root {r : Rte} (hr : r ∈ panels) (ho : old r) :
    ∃ cs : CompactForest N, r.tree = .fork (stamp 0) cs ∧
      stamp 0 ∉ forestForkNodes cs ∧
      ∃ U V : CompactTree N, U ∈ cs.trees ∧ V ∈ cs.trees ∧ U ≠ V ∧
        mark 0 false ∈ U.labels ∧ mark 0 true ∈ V.labels := by
  have hR := panel_route hr
  have hn := route_nodup hR
  have hN x : x ∈ r.tree.labels ↔ x ∈ names := by rw [route_labels hR, Multiset.mem_coe]
  have h0 : stamp 0 ∈ r.tree.forkNodes := (route_has_slot hR _).mpr (.inr (by simp [initial_nodes]))
  have hWindow := unique_slot (route_clocks_nodup hR) h0
  obtain ⟨S, cs, hTree, hS, hCs⟩ := r.tree.windowFork_unique_spine {stamp 0} (stamp 0) hWindow
  have hIn x y (hx : x ∈ names) (hy : y ∈ names) (hs : r.tree.sharedLevel x y = stamp 0) :
      x ∈ (CompactTree.fork (stamp 0) cs).labels ∧ y ∈ (CompactTree.fork (stamp 0) cs).labels := by
    rw [hTree] at hs
    exact S.mem_of_sharedLevel_excluded _ _ (stamp_lt_one _) (S.excludesClock_of_avoidsWindow
      {stamp 0} _ (mem_singleton _) hS) x y (hTree ▸ (hN x).mpr hx) (hTree ▸ (hN y).mpr hy) hs
  have hEdge := hIn _ _ (by decide : mark 0 false ∈ names) (by decide : mark 0 true ∈ names) ho
  have hx := hIn sideLeft currentLeft (by decide) (by decide) (original_sides hR false)
  have hy := hIn sideRight currentLeft (by decide) (by decide) (original_sides hR true)
  have hRight := hIn sideLeft currentRight (by decide) (by decide) (by
    rw [original_split hR]
    all_goals simp [initial_eq, twig, labels, forestLabels, sharedLevel, sharedLevelForest])
  have hNear : (CompactTree.fork (stamp 0) cs).sharedLevel currentLeft currentRight = stamp 1 :=
    (S.level_in_plug _ (hTree ▸ hn) hx.2 hRight.2).symm.trans (hTree ▸ original_left hR)
  have hxp : stamp 1 ∈ (CompactTree.fork (stamp 0) cs).forkNodes :=
    hNear ▸ ((CompactTree.fork (stamp 0) cs).sharedLevel_cases currentLeft currentRight).resolve_left
      (hNear.symm ▸ (stamp_lt_one 1).ne)
  have hc : mark 1 false ∈ (CompactTree.fork (stamp 0) cs).labels ∧
      mark 1 true ∈ (CompactTree.fork (stamp 0) cs).labels := by
    have hq : stamp 1 ∈ r.tree.forkNodes := hTree.symm ▸ CompactTree.plug_forkNodes S _ hxp
    have hOne := unique_slot (route_clocks_nodup hR) hq
    have hOut : S.avoidsWindow {stamp 1} := outside_slot S _ hxp (hTree ▸ hOne)
    exact S.mem_of_sharedLevel_excluded _ _ (stamp_lt_one _) (S.excludesClock_of_avoidsWindow
      {stamp 1} _ (mem_singleton _) hOut) _ _
      (hTree ▸ (hN _).mpr (by decide : mark 1 false ∈ names))
      (hTree ▸ (hN _).mpr (by decide : mark 1 true ∈ names)) (hTree ▸ panel_retained hr)
  have hHole : S = .hole := by
    apply root_of_all_labels S _ (hTree ▸ route_reduced hR (by
      simp [initial_eq, twig, Reduced, ReducedForest, CompactForest.length])) (hTree ▸ hn)
    rw [← hTree]
    intro x hx'
    have hu := (hN x).mp hx'
    simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hEdge.1
    · exact hEdge.2
    · exact hc.1
    · exact hc.2
    · exact hx.1
    · exact hy.1
    · exact hx.2
    · exact hRight.2
  have hEq : r.tree = .fork (stamp 0) cs := by simpa only [hHole, Heat.Spine.plug] using hTree
  have hq0 : stamp 0 ∉ forestForkNodes cs := by
    intro hq
    have hk := (CompactForest.mem_windowForks {stamp 0} _ cs).mpr ⟨mem_singleton _, hq⟩
    simp [hCs] at hk
  obtain ⟨U, hU, hu⟩ := (CompactForest.label_mem_trees cs (mark 0 false)).mp hEdge.1
  obtain ⟨V, hV, hv⟩ := (CompactForest.label_mem_trees cs (mark 0 true)).mp hEdge.2
  refine ⟨cs, hEq, hq0, U, V, hU, hV, ?_, hu, hv⟩
  rintro rfl
  have hnf : (forestLabels cs).Nodup := by rw [hEq] at hn; exact hn
  have hsplit := CompactForest.sameChild_level hnf (stamp 0) hU hu hv
  have ho' : r.tree.sharedLevel (mark 0 false) (mark 0 true) = stamp 0 := ho
  rw [hEq] at ho'
  have hq := hsplit.symm.trans ho'
  have hNode := (U.sharedLevel_cases (mark 0 false) (mark 0 true)).resolve_left
    (hq.symm ▸ (stamp_lt_one 0).ne)
  have hmem := child_window_mem hU ((U.mem_windowForks {stamp 0} (stamp 0)).mpr
    ⟨mem_singleton _, hq ▸ hNode⟩)
  exact Multiset.notMem_zero _ (hCs ▸ hmem)

private lemma off_child {r : Rte} (hr : r ∈ panels) (ho : old r) :
    ∃ (cs : CompactForest N) (U : CompactTree N) (s : Bool),
      r.tree = .fork (stamp 0) cs ∧ stamp 0 ∉ forestForkNodes cs ∧ U ∈ cs.trees ∧
      mark 0 s ∈ U.labels ∧ ∀ x ∈ U.labels, x = sideLeft ∨ x = sideRight ∨ x = mark 0 s := by
  obtain ⟨cs, hTree, hn0, A, B, hA, hB, hAB, ha, hb⟩ := old_root hr ho
  have hs := original_left (panel_route hr)
  have ht := panel_retained hr
  have hn := route_nodup (panel_route hr)
  have hclocks := route_clocks_nodup (panel_route hr)
  have hnames := route_labels (panel_route hr)
  rw [hTree] at hs ht hn hclocks hnames
  have hnf : (forestLabels cs).Nodup := hn
  have hcf : (cs.windowForks univ).Nodup := by
    simp only [windowForks, Set.mem_univ, ite_true] at hclocks
    exact (Multiset.nodup_cons.mp hclocks).2
  have hne : stamp 1 ≠ stamp 0 := by simp [stamp_eq_iff]
  obtain ⟨C, hC, hL, hR, hpc⟩ := child_with_split hnf hne (stamp_lt_one 1).ne hs
  obtain ⟨E, hE, hm₁, hm₂, hpe⟩ := child_with_split hnf hne (stamp_lt_one 1).ne ht
  have e := unique_child_clock cs (stamp 1) hcf hE hC hpe hpc
  subst E
  have pick (U V : CompactTree N) (hU : U ∈ cs.trees) (hV : V ∈ cs.trees)
      (hUC : U ≠ C) (hUV : U ≠ V) (s : Bool)
      (h₂ : mark 0 (!s) ∈ V.labels) :
      ∀ x ∈ U.labels, x = sideLeft ∨ x = sideRight ∨ x = mark 0 s := by
    have notC {x : N} (hx : x ∈ C.labels) : x ∉ U.labels :=
      fun hu => hUC (CompactForest.unique_label_child hnf hU hC hu hx)
    have notV : mark 0 (!s) ∉ U.labels := fun hu =>
      hUV (CompactForest.unique_label_child hnf hU hV hu h₂)
    intro x hx
    have hx' : x ∈ names := Multiset.mem_coe.mp (hnames ▸
      ((CompactForest.label_mem_trees cs x).mpr ⟨U, hU, hx⟩ : x ∈ (CompactTree.fork (stamp 0) cs).labels))
    simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases s
      · exact .inr (.inr rfl)
      · exact (notV hx).elim
    · cases s
      · exact (notV hx).elim
      · exact .inr (.inr rfl)
    · exact (notC hm₁ hx).elim
    · exact (notC hm₂ hx).elim
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact (notC hL hx).elim
    · exact (notC hR hx).elim
  by_cases hac : A = C
  · exact ⟨cs, B, true, hTree, hn0, hB, hb, pick B A hB hA
      (fun e => hAB (hac.trans e.symm)) hAB.symm true ha⟩
  · exact ⟨cs, A, false, hTree, hn0, hA, ha, pick A B hA hB hac hAB false hb⟩

mutual
  private theorem step_ordered {X : Type} (σ : Times) {x : X} {u a : Level}
      {T : CompactTree X} {s : Step (CompactTree X)} (hs : s ∈ steps x u a T)
      (ha : s.draw.Allows σ) (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) :
      Deletion.Ordered (σ a) (s.result.retimeClocks σ) := by
    cases T with
    | leaf M =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨ha.1.le, trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨v, hv, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, forest_step_ordered σ hv ha hT.2⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · exact ⟨ha.1.le, ⟨ha.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forest_step_ordered {X : Type} (σ : Times) {x : X} {u a : Level}
      {cs : CompactForest X} {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs)
      (ha : s.draw.Allows σ) (hc : Deletion.OrderedForest (σ a) (cs.retimeClocks σ)) :
      Deletion.OrderedForest (σ a) (s.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T ts =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact ⟨step_ordered σ hv ha hc.1, hc.2⟩
      · exact ⟨hc.1, forest_step_ordered σ hv ha hc.2⟩
  termination_by structural cs
end

private lemma route_ordered {X : Type} (σ : Times) {a : Level} {l : List (X × Level)}
    {T : CompactTree X} {r : Route X} (hr : r ∈ routes a l T) (ha : r.allowed σ)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) :
    Deletion.Ordered (σ a) (r.tree.retimeClocks σ) := by
  induction l generalizing T r with
  | nil =>
    simp only [routes, List.mem_singleton] at hr
    subst r
    exact hT
  | cons z l ih =>
    obtain ⟨x, u⟩ := z
    rw [routes] at hr
    obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact ih (r := v) hv (fun j hj => ha j (List.mem_cons_of_mem _ hj))
      (step_ordered σ hs (ha _ List.mem_cons_self) hT)

private lemma assigned_current_ge (d : Row) (b : Mode) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    {z : LongList} (hz : z.2 ≤ z.1) : z.2 ≤ clockAt d b h z := by
  cases b
  · have hm := (Heat.CompactRow.trialVarianceClock_properties d.D d.hc).2.1
    apply hm.le_iff_le.mp
    simp only [clockAt, Bool.false_eq_true, ite_false, varianceMap_trialClockEquiv_symm]
    have hv : (varianceMap d.D z.2 : ℝ) ≤ varianceMap d.D z.1 := hm.monotone hz
    let m := (1-h)*(varianceMap d.D z.2 : ℝ)+h*(varianceMap d.D z.1 : ℝ)
    have hlow : (varianceMap d.D z.2 : ℝ) ≤ m := by dsimp [m]; nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hv)]
    have hhigh : m ≤ (varianceMap d.D z.1 : ℝ) := by
      dsimp [m]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hv)]
    have he : m ∈ Icc (0 : ℝ) 1 := ⟨(varianceMap d.D z.2).2.1.trans hlow, hhigh.trans (varianceMap d.D z.1).2.2⟩
    change (varianceMap d.D z.2 : ℝ) ≤ (kernelLevel m : ℝ)
    exact hlow.trans_eq (congrArg Subtype.val (show kernelLevel m = ⟨m, he⟩ from
      projIcc_of_mem zero_le_one he)).symm
  · exact hz

private lemma assigned_order (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (z : LongList) (hh : h ∈ Icc (0 : ℝ) 1) (hz : Good d z) (hr : r ∈ panels) (ho : old r)
    (ha : r.allowed (assign d b h r u z z.2)) :
    Deletion.Ordered 0 (r.tree.retimeClocks (assign d b h r u z z.2)) := by
  let σ := assign d b h r u z z.2
  have hs : stamp 1 ≠ stamp 0 := by simp [stamp_eq_iff]
  have hq : σ (stamp 0) = z.2 := by simp [σ, assign]
  have hp : σ (stamp 1) = clockAt d b h z := by simp [σ, assign, hs]
  have h0 : σ 0 = 0 := by
    have he : ∀ j : Fin 6, (0 : Level) ≠ stamp j := fun j => (stamp_pos j).ne
    have hf : (0 : Level) ∉ outerSlots r := by
      intro hm
      have hk := (freeSlots_sub (panel_route hr)).subset (List.mem_toFinset.mp (Finset.mem_erase.mp hm).2)
      simp [insertions, he] at hk
    have ho' : split r = stamp 0 := ho
    simp [σ, assign, he, ho', hf]
  rw [← h0]
  apply route_ordered σ (panel_route hr) ha
  rw [initial_eq]
  simpa only [CompactTree.retimeClocks, CompactForest.retimeClocks, twig, Deletion.Ordered,
    Deletion.OrderedForest, h0, hq, hp, true_and, and_true] using
    (show (0 : Level) ≤ z.2 ∧ z.2 ≤ clockAt d b h z from ⟨bot_le, assigned_current_ge d b hh hz.2.1⟩)

private def currentMask : N → Bool := keepPair currentLeft currentRight
private def offMask : N → Bool := keepPair (mark 0 false) (mark 0 true)
private def retainedMask : N → Bool := keepPair (mark 1 false) (mark 1 true)

private lemma active_labels {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) :
    r.tree.labels = (active (O := O) {0, 1}).val := by
  rw [route_labels hr]
  apply (Multiset.Nodup.ext (Multiset.coe_nodup.mpr names_nodup) (active _).nodup).mpr
  intro x
  rw [← Finset.mem_def]
  rcases x with ⟨a, b⟩ | ⟨i, b⟩
  · rw [Multiset.mem_coe]
    refine ⟨fun _ => active_original _ _, fun _ => ?_⟩
    cases a with
    | none => cases b <;> decide
    | some j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      cases b <;> decide
  · change Sum.inr (i, b) ∈ (names : Multiset N) ↔ mark i b ∈ active ({0, 1} : Labels)
    rw [Multiset.mem_coe, active_mark]
    cases b <;> simp [names, mark, Finset.mem_insert, Finset.mem_singleton]

private lemma scalar_factor_eq (d : Row) (T : Tree) (hT : Deletion.Ordered 0 T)
    (hL : T.labels = (active (O := O) {0, 1}).val) :
    projectedScalarFactor d.D SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1 T =
      scalarFactor d.Q d.D.profile.val (pair SKSharp.Long.Spine.left SKSharp.Long.Spine.right) {0, 1} T := by
  have e := scalarFactor_two_selected d.Q d.D.profile.val SKSharp.Long.Spine.left
    SKSharp.Long.Spine.right (by decide) 0 1 (by decide) T (forward 0 T hT) hL
  have hR : d.Q.scalarRate = scalarSpeed d.D := Heat.CompactRow.ofTrial_scalarRate d.D d.hm d.size d.ht d.hc
  have hC : d.Q.levelClock = varianceMap d.D := Heat.CompactRow.ofTrial_levelClock d.D d.hm d.ht d.hc
  rw [hR, hC] at e
  unfold projectedScalarFactor
  rw [Rearranged.restore_ordered _ _ _ (forward 0 T hT)]
  exact e.symm

private lemma moment_zero_at_root (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (cs : CompactForest N) (U : Tree) (hU : U ∈ cs.trees) (K : N → Bool)
    (hOne : (U.labels.filter (fun x => K x = true)).card = 1) :
    scalarSelected β μ K (.fork 0 cs) = 0 := by
  obtain ⟨L, R, rfl⟩ := CompactForest.locate_tree U cs hU
  have hm : Scalar.scalarMagnetization β μ 0 0 = 0 := by
    have h := parisiGradient_odd β hβ μ 0 0 (show (0 : Level).val ∈ Icc (0 : ℝ) 1 from (0 : Level).property)
    change Scalar.scalarMagnetization β μ 0 (-0) = -Scalar.scalarMagnetization β μ 0 0 at h
    rw [neg_zero] at h
    linarith
  change compactTransition β μ 0 0 (maskedScalarForest β μ (max 0 0) K (L.append (.cons U R))) 0 = 0
  rw [max_self, compactTransition_self β hβ μ 0
    (continuous_maskedScalarForest_field β μ 0 K _).measurable, maskedScalarForest_append]
  change maskedScalarForest β μ 0 K L 0 *
    (maskedScalarTree β μ 0 K U 0 * maskedScalarForest β μ 0 K R 0) = 0
  rw [maskedScalarTree_single β hβ μ 0 U K hOne, hm, zero_mul, mul_zero]

private lemma connected_zero_at_root (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (cs : CompactForest N) (U : Tree) (hU : U ∈ cs.trees) (s : Bool) (hn : U.labels.Nodup)
    (hx : mark 0 s ∈ U.labels)
    (hSel : ∀ x ∈ U.labels, x = sideLeft ∨ x = sideRight ∨ x = mark 0 s) :
    scalarThreeConnected β μ currentMask offMask retainedMask (.fork 0 cs) = 0 := by
  have vanish (K : N → Bool) (hkeep : K (mark 0 s) = true) (hLeft : K sideLeft = false)
      (hRight : K sideRight = false) : scalarSelected β μ K (.fork 0 cs) = 0 := by
    apply moment_zero_at_root β hβ μ cs U hU K
    suffices he : U.labels.filter (fun x => K x = true) = {mark 0 s} by rw [he, Multiset.card_singleton]
    apply (Multiset.Nodup.ext (hn.filter _) (Multiset.nodup_singleton _)).mpr
    intro z
    rw [Multiset.mem_filter, Multiset.mem_singleton]
    constructor
    · rintro ⟨hz, hk⟩
      rcases hSel z hz with rfl | rfl | he
      · simp [hLeft] at hk
      · simp [hRight] at hk
      · exact he
    · rintro rfl
      exact ⟨hx, hkeep⟩
  have keepOff : offMask (mark 0 s) = true := by cases s <;> simp [offMask, keepPair, mark]
  have h0 := vanish offMask keepOff
    (by simp [offMask, keepPair, mark]) (by simp [offMask, keepPair, mark])
  have h1 := vanish (fun z => offMask z || retainedMask z)
    (by simp [keepOff]) (by simp [offMask, retainedMask, keepPair, mark])
    (by simp [offMask, retainedMask, keepPair, mark])
  have h2 := vanish (fun z => currentMask z || offMask z)
    (by simp [keepOff]) (by simp [currentMask, offMask, keepPair, mark])
    (by simp [currentMask, offMask, keepPair, mark])
  have h3 := vanish (fun z => (currentMask z || offMask z) || retainedMask z)
    (by simp [keepOff]) (by simp [currentMask, offMask, retainedMask, keepPair, mark])
    (by simp [currentMask, offMask, retainedMask, keepPair, mark])
  simp only [scalarThreeConnected, h0, h1, h2, h3, mul_zero, zero_mul, sub_zero, add_zero]

private lemma ordered_forest_lower {X : Type} {a b : Level} (hab : a ≤ b) (cs : CompactForest X)
    (h : Deletion.OrderedForest b cs) : Deletion.OrderedForest a cs := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => trivial
  | cons T ts _ ih => exact ⟨h.1.mono hab, ih h.2⟩

private lemma retimed_child {X : Type} (σ : Times) {cs : CompactForest X} {U : CompactTree X}
    (hU : U ∈ cs.trees) : U.retimeClocks σ ∈ (cs.retimeClocks σ).trees := by
  obtain ⟨L, R, rfl⟩ := CompactForest.locate_tree U cs hU
  rw [CompactForest.retime_append, CompactForest.retimeClocks, Heat.Spine.forestTrees_append]
  exact List.mem_append.mpr (.inr List.mem_cons_self)

private lemma retime_root_zero (d : Row) {r : Rte} (hr : r ∈ panels) (ho : old r)
    (σ : Times) (hT : Deletion.Ordered 0 (r.tree.retimeClocks σ)) :
    let T := r.tree.retimeClocks (Function.update σ (stamp 0) 0)
    Deletion.Ordered 0 T ∧ projectedScalarFactor d.D SKSharp.Long.Spine.left
      SKSharp.Long.Spine.right 0 1 T = 0 := by
  intro T
  obtain ⟨cs, U, s, hTree, hCs, hU, hx, hSel⟩ := off_child hr ho
  have he : T = .fork 0 (cs.retimeClocks σ) := by
    dsimp [T]
    rw [hTree, CompactTree.retimeClocks, Function.update_self, update_forest σ 0 hCs]
  rw [hTree, CompactTree.retimeClocks] at hT
  have hOrd : Deletion.Ordered 0 T := he.symm ▸
    (show Deletion.Ordered 0 (.fork 0 (cs.retimeClocks σ)) from
      ⟨le_rfl, ordered_forest_lower bot_le _ hT.2⟩)
  refine ⟨hOrd, ?_⟩
  unfold projectedScalarFactor
  rw [Rearranged.restore_ordered _ _ _ (forward 0 T hOrd), he, CompactTree.retimeClocks,
    (Heat.CompactRow.trialVarianceClock_properties d.D d.hc).2.2.1]
  have hRate : d.Q.scalarRate = scalarSpeed d.D := Heat.CompactRow.ofTrial_scalarRate d.D d.hm d.size d.ht d.hc
  have hβ : siteScalarBeta d.D ≠ 0 := by
    unfold siteScalarBeta
    rw [← hRate]
    exact (Real.sqrt_pos.mpr d.Q.scalarRate_pos).ne'
  have hn : (forestLabels cs).Nodup := by
    have h := route_nodup (panel_route hr)
    rwa [hTree] at h
  have hUn : U.labels.Nodup := by
    obtain ⟨L, R, he⟩ := CompactForest.locate_tree U cs hU
    rw [he, Heat.Spine.append_labels, forestLabels] at hn
    exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hn).2.1).1
  exact connected_zero_at_root _ hβ _ _ _ (retimed_child _ (retimed_child _ hU)) s
    (by simpa only [CompactTree.retime_labels] using hUn)
    (by simpa only [CompactTree.retime_labels] using hx)
    (by simpa only [CompactTree.retime_labels] using hSel)

private def motionCap (β : ℝ) : ℝ := cumulantMoveCap 2 * scalarMovingSlopeCap β 14 14

private lemma slope_beta_mono {a b : ℝ} (h : a^2 ≤ b^2) :
    scalarMovingSlopeCap a 14 14 ≤ scalarMovingSlopeCap b 14 14 := by
  unfold scalarMovingSlopeCap scalarTreeSlopeCap
  have hExp := Real.exp_le_exp.mpr h
  gcongr

private lemma route_size_le {r : Rte} (hr : r ∈ panels) : r.tree.size ≤ 14 := by
  have h := (route_size (panel_route hr)).1
  exact h

private lemma projected_route_bound (d : Row) {r : Rte} (hr : r ∈ panels) (ho : old r)
    (σ : Times) (hT : Deletion.Ordered 0 (r.tree.retimeClocks σ)) :
    |projectedScalarFactor d.D SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1
      (r.tree.retimeClocks σ)| ≤ motionCap d.β * (varianceMap d.D (σ (stamp 0)) : ℝ) := by
  let q := σ (stamp 0)
  let T := r.tree.retimeClocks σ
  let T0 := r.tree.retimeClocks (Function.update σ (stamp 0) 0)
  have hR := panel_route hr
  have hq : stamp 0 ∈ r.tree.forkNodes := (route_has_slot hR _).mpr (.inr (by simp [initial_nodes]))
  have hw := unique_slot (route_clocks_nodup hR) hq
  have he : r.tree.retimeClocks (Function.update σ (stamp 0) q) = T := by
    rw [Function.update_eq_self]
  have hL := active_labels hR
  have hL' : T.labels = (active (O := O) {0, 1}).val := (retime_labels _ _).trans hL
  have hL0 : T0.labels = (active (O := O) {0, 1}).val := (retime_labels _ _).trans hL
  obtain ⟨hT0, hz⟩ := retime_root_zero d hr ho σ hT
  have hClock : d.Q.levelClock = varianceMap d.D :=
    Heat.CompactRow.ofTrial_levelClock d.D d.hm d.ht d.hc
  have h := scalarFactor_symbolicSlot_lipschitz d.Q d.D.profile.val SKSharp.Long.Spine.left
    SKSharp.Long.Spine.right (by decide) {0, 1} r.tree σ (stamp 0) 0 q hw hL hT0 (he.symm ▸ hT)
  dsimp only at h
  rw [he, ← scalar_factor_eq d T hT hL', ← scalar_factor_eq d T0 hT0 hL0, hz,
    sub_zero, d.Q.levelClock_zero, show ((0 : Level) : ℝ) = 0 from rfl, sub_zero,
    abs_of_nonneg (d.Q.levelClock q).property.1, hClock] at h
  have hRate : (Real.sqrt d.Q.scalarRate)^2 ≤ d.β^2 := by
    rw [Real.sq_sqrt d.Q.scalarRate_pos.le]
    exact d.hDB ▸ scalarRate_le d.Q
  have hSize := route_size_le hr
  have hCap := (scalarMovingSlopeCap_mono (Real.sqrt d.Q.scalarRate) hSize hSize).trans
    (slope_beta_mono hRate)
  have hCard : ({0, 1} : Labels).card = 2 := by decide
  rw [hCard] at h
  refine h.trans ?_
  calc
    _ ≤ cumulantMoveCap 2 * (scalarMovingSlopeCap d.β 14 14 * (varianceMap d.D q : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCap (varianceMap d.D q).property.1)
        (cumulantMoveCap_nonneg 2)
    _ = _ := by unfold motionCap; ring

private lemma route_factor_bound (d : Row) {r : Rte} (hr : r ∈ panels) (σ : Times)
    (ha : r.allowed σ) :
    |r.factor (.ofFree d.D.s (freeMeasure d.D)) σ| ≤ (16 : ℝ)^4 := by
  let ν := freeMeasure d.D
  let w := CompactWeights.ofFree d.D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite d.D.profile.val d.D.s
  have hw := CompactWeights.ofFree_bounded d.D.s ν
  have hmass : ‖d.D.s‖ + ν.real univ = 1 := by
    rw [Real.norm_of_nonneg d.D.floorRange.1.le]
    exact freeMass d.D
  rw [hmass] at hw
  change |r.factor w σ| ≤ _
  rw [r.factor_eq, ite_eq_left ha, ← Real.norm_eq_abs]
  have h := route_coeff_bound hw (panel_route hr) σ
  simpa only [initial_eq, CompactTree.size, CompactForest.size, twig, insertions,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat,
    mul_one, show (1 : ℝ) + (1 + 14) = 16 by norm_num] using h

private lemma coef_bound (d : Row) (b : Mode) : |coef d b| ≤ d.β^4 := by
  have ha : d.Q.alpha ≤ d.β^2 := d.hDB ▸ alpha_le d.Q
  have hs : d.Q.scalarRate ≤ d.β^2 := d.hDB ▸ scalarRate_le d.Q
  cases b
  · change |d.Q.alpha*d.Q.scalarRate/4| ≤ _
    rw [abs_of_nonneg (div_nonneg (mul_nonneg d.Q.alpha_pos.le d.Q.scalarRate_pos.le) (by norm_num))]
    have h := mul_le_mul ha hs d.Q.scalarRate_pos.le (sq_nonneg d.β)
    nlinarith only [h, sq_nonneg (d.β^2)]
  · change |d.Q.alpha^2/4| ≤ _
    rw [abs_of_nonneg (by positivity : 0 ≤ d.Q.alpha^2/4)]
    have h := pow_le_pow_left₀ d.Q.alpha_pos.le ha 2
    nlinarith only [h, sq_nonneg (d.β^2)]

private def gateCap (β far : ℝ) : ℝ := β^4 * (16:ℝ)^4 * (motionCap β * far)

private lemma weight_bound (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (z : LongList) (hh : h ∈ Icc (0 : ℝ) 1) (hz : Good d z) (hr : r ∈ panels) (ho : old r) :
    |weight d b h r u z z.2| ≤ gateCap d.β d.K.far * d.v := by
  let σ := assign d b h r u z z.2
  have hq : σ (stamp 0) = z.2 := by simp [σ, assign]
  have hφ : (varianceMap d.D z.2 : ℝ) ≤ d.K.far * d.v := (hz.2.2.2 _ (by simp)).1.2
  have hM : 0 ≤ motionCap d.β :=
    mul_nonneg (cumulantMoveCap_nonneg _) (scalarMovingSlopeCap_nonneg _ _ _)
  have hv : 0 ≤ d.v := mul_nonneg (pow_nonneg (by norm_num) _) d.D.floorRange.1.le
  have hFar : 0 ≤ d.K.far := d.K.positive.2.2.1.le
  have hPos : 0 ≤ gateCap d.β d.K.far :=
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) (mul_nonneg hM hFar)
  change |coef d b * r.factor (.ofFree d.D.s (freeMeasure d.D)) σ *
    projectedScalarFactor d.D SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1 (r.tree.retimeClocks σ)| ≤ _
  by_cases ha : r.allowed σ
  · have hT := assigned_order d b h r u z hh hz hr ho ha
    have hm := projected_route_bound d hr ho σ hT
    rw [hq] at hm
    rw [abs_mul, abs_mul]
    calc
      _ ≤ d.β^4 * (16:ℝ)^4 * (motionCap d.β * (d.K.far * d.v)) :=
        mul_le_mul
          (mul_le_mul (coef_bound d b) (route_factor_bound d hr σ ha) (abs_nonneg _) (by positivity))
          (hm.trans (mul_le_mul_of_nonneg_left hφ hM)) (abs_nonneg _) (by positivity)
      _ = _ := by unfold gateCap; ring
  · rw [r.factor_eq, ite_eq_right ha, mul_zero, zero_mul, abs_zero]
    exact mul_nonneg hPos hv

public theorem SpineOldGate : SKSharp.Long.Spine.OldGateStatement := by
  intro _ β _ K R _
  refine ⟨max 1 (gateCap β K.far), 0, le_max_left _ _, le_rfl, Filter.Eventually.of_forall ?_⟩
  intro n d hβd hK _ _ t ht hd b h hh r hr ho z hz
  simp only [Real.rpow_zero, mul_one] at ht
  have he : d.K.far = K.far := by
    subst β
    exact congrArg Constants.far (eq_of_heq hK)
  have hc : gateCap d.β d.K.far ≤ t := by
    rw [he, hβd]
    exact (le_max_right _ _).trans ht
  exact Filter.Eventually.of_forall fun u =>
    (weight_bound d b h r u z hh hz hr ho).trans (mul_le_mul_of_nonneg_right hc hd.pos.2.2.2.2.1.le)

end
end SKSharp.Long.Proofs
