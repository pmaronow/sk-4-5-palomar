module
public import SX.Long.Statements.SpineFresh
import HeatSpineThreeSlots
import ShortMixedAnchorPriceRead
import EnergyMixedRead

namespace SKSharp.Long.Proofs

open Filter MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.CompactShape Heat.CompactTree
open UpperFlank Thermal Scalar
open scoped Classical ENNReal InnerProductSpace

noncomputable section

set_option maxHeartbeats 800000

private abbrev anchor : Spine.N := .inl Spine.left
private abbrev endpoint (j : Bool) : Spine.N := mark 0 j
private abbrev selected : Finset Spine.N := insert anchor Spine.pairOnly

private theorem stamp_eq {i j : Fin 6} : Spine.stamp i = Spine.stamp j ↔ i = j := by
  constructor
  · intro h
    have e : ((i.val : ℝ) + 1) / 8 = ((j.val : ℝ) + 1) / 8 := congrArg Subtype.val h
    have e' : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast e')
  · rintro rfl
    rfl

private theorem stamp_pos (j : Fin 6) : 0 < Spine.stamp j := by
  change (0 : ℝ) < ((j.val : ℝ) + 1) / 8
  positivity

private theorem stamp_lt_top (j : Fin 6) : Spine.stamp j < 1 := by
  change ((j.val : ℝ) + 1) / 8 < 1
  have h : (j.val : ℝ) < 6 := by exact_mod_cast j.isLt
  linarith

private theorem initial_shape : Spine.initial = .fork (Spine.stamp 0)
    (.cons (twig (.inl (some 0, false))) (.cons (twig (.inl (some 0, true)))
      (.cons (.fork (Spine.stamp 1) (.cons (twig anchor) (.cons (twig (.inl Spine.right)) .nil))) .nil))) := rfl

private theorem initial_nodes (p : Level) : p ∈ Spine.initial.forkNodes ↔
    p = Spine.stamp 0 ∨ p = Spine.stamp 1 := by
  rw [initial_shape]
  simp [forkNodes, forestForkNodes, twig]

private theorem unused_initial : Unused (0 : Level) Spine.initial Spine.insertions := by
  refine ⟨by simp [Spine.insertions, stamp_eq], ?_⟩
  intro x hx
  simp only [Spine.insertions, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    exact ⟨(stamp_pos _).ne', by simp [initial_nodes, stamp_eq]⟩

private theorem route_labels {r : Spine.Rte} (hr : r ∈ routes 0 Spine.insertions Spine.initial) :
    r.tree.labels.Nodup ∧ ∀ x ∈ selected, x ∈ r.tree.labels := by
  rw [route_names hr, initial_shape]
  simp only [Spine.insertions, List.map_cons, List.map_nil, ← Multiset.cons_coe, Multiset.coe_nil,
    CompactTree.labels, forestLabels, twig, Multiset.cons_add, Multiset.zero_add, Multiset.add_zero]
  constructor
  · simp [mark, Spine.left, Spine.right]
  · intro x hx
    simp only [Finset.mem_insert, Spine.pairOnly, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp

private theorem route_clock_mem {r : Spine.Rte} (hr : r ∈ routes 0 Spine.insertions Spine.initial)
    {p : Level} (hp : p ∈ r.tree.forkNodes) : p ∈ r.freeSlots ∨ p = Spine.stamp 0 ∨ p = Spine.stamp 1 := by
  simpa only [initial_nodes] using (route_has_slot hr p).mp hp

private theorem route_slot_stamp {r : Spine.Rte} (hr : r ∈ routes 0 Spine.insertions Spine.initial)
    {p : Level} (hp : p ∈ r.freeSlots) : ∃ j : Fin 6, p = Spine.stamp j := by
  have h := (freeSlots_sub hr).subset hp
  simp only [Spine.insertions, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

private theorem route_clock_lt_top {r : Spine.Rte} (hr : r ∈ routes 0 Spine.insertions Spine.initial)
    {p : Level} (hp : p ∈ r.tree.forkNodes) : p < 1 := by
  rcases route_clock_mem hr hp with h | rfl | rfl
  · obtain ⟨j, rfl⟩ := route_slot_stamp hr h
    exact stamp_lt_top j
  · exact stamp_lt_top _
  · exact stamp_lt_top _

private theorem assign_top (d : Row) (b : Bool) (h : ℝ) {r : Spine.Rte}
    (hr : r ∈ routes 0 Spine.insertions Spine.initial) (u : Spine.Slots r) (z : LongList)
    (y : Level) (hs : Spine.split r ∈ r.tree.forkNodes) : Spine.assign d b h r u z y 1 = 1 := by
  have hfree : (1 : Level) ∉ r.freeSlots := fun hmem => by
    obtain ⟨j, eq⟩ := route_slot_stamp hr hmem
    exact (stamp_lt_top j).ne eq.symm
  simp [Spine.assign, (stamp_lt_top 0).ne', (stamp_lt_top 1).ne',
    (route_clock_lt_top hr hs).ne', Spine.outerSlots, hfree]

private theorem live_split_ne_current {r : Spine.Rte} (hr : Spine.live r) : Spine.split r ≠ Spine.stamp 1 := by
  intro he
  have h := hr.2
  unfold Spine.split at he
  by_cases hs : r.tree.shareLeaf (mark 1 false) (mark 1 true) <;>
    simp [clockGateProduct, mixedSplitGates, clockGateFactor, hardClockGate, hr.1, he, hs] at h

private theorem clock_lower (d : Row) (z : LongList) (hz : z.2 ≤ z.1) (b : Bool) (h : ℝ)
    (hh : h ∈ Icc (0 : ℝ) 1) : z.2 ≤ Spine.clockAt d b h z := by
  cases b
  · simp only [Spine.clockAt, Bool.false_eq_true, ite_false]
    let e := trialClockEquiv d.D d.hc
    have he := trialClockEquiv_strictMono d.D d.hc
    let m := (1 - h) * (varianceMap d.D z.2 : ℝ) + h * (varianceMap d.D z.1 : ℝ)
    have hz' : (varianceMap d.D z.2 : ℝ) ≤ (varianceMap d.D z.1 : ℝ) := by
      have he' := he.monotone hz
      rw [trialClockEquiv_eq] at he'
      exact he'
    have hm₁ : (varianceMap d.D z.2 : ℝ) ≤ m := by
      dsimp [m]
      nlinarith only [mul_nonneg hh.1 (sub_nonneg.mpr hz')]
    have hm₂ : m ≤ (varianceMap d.D z.1 : ℝ) := by
      dsimp [m]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hz')]
    have hm : m ∈ Icc (0 : ℝ) 1 := ⟨(varianceMap d.D z.2).property.1.trans hm₁,
      hm₂.trans (varianceMap d.D z.1).property.2⟩
    change z.2 ≤ e.symm (kernelLevel m)
    apply he.le_iff_le.mp
    rw [e.apply_symm_apply]
    change (e z.2 : ℝ) ≤ ((kernelLevel m : Level) : ℝ)
    rw [show e z.2 = varianceMap d.D z.2 from congrFun (trialClockEquiv_eq _ _) _,
      show ((kernelLevel m : Level) : ℝ) = m from congrArg Subtype.val (projIcc_of_mem zero_le_one hm)]
    exact hm₁
  · simpa [Spine.clockAt] using hz

mutual
  private theorem forward_step {X : Type} (σ : Times) (x : X) (u a : Level)
      (T : CompactTree X) {s : Step (CompactTree X)} (hs : s ∈ steps x u a T)
      (hT : (T.retimeClocks σ).forward (σ a)) (hd : s.draw.Allows σ) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨hd.1.le, trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with ⟨s, hs, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, forward_forest_step σ x u p cs hs hT.2 hd⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · exact ⟨hd.1.le, ⟨hd.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forward_forest_step {X : Type} (σ : Times) (x : X) (u a : Level)
      (cs : CompactForest X) {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs)
      (hT : (cs.retimeClocks σ).forward (σ a)) (hd : s.draw.Allows σ) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact ⟨forward_step σ x u a T hs hT.1 hd, hT.2⟩
      · exact ⟨hT.1, forward_forest_step σ x u a cs hs hT.2 hd⟩
  termination_by structural cs
end

private theorem forward_route {X : Type} (σ : Times) (a : Level) (l : List (X × Level))
    {T : CompactTree X} {r : Route X} (hr : r ∈ routes a l T)
    (hT : (T.retimeClocks σ).forward (σ a)) (ha : r.allowed σ) :
    (r.tree.retimeClocks σ).forward (σ a) := by
  induction l generalizing r T with
  | nil =>
    simp only [routes, List.mem_singleton] at hr
    subst r
    exact hT
  | cons v l ih =>
    obtain ⟨x, u⟩ := v
    rw [routes] at hr
    obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact ih (r := q) hq (forward_step σ x u a T hs hT (ha _ List.mem_cons_self))
      (fun g hg => ha g (List.mem_cons_of_mem _ hg))

private theorem assigned_forward (d : Row) (b : Bool) (h : ℝ) (hh : h ∈ Icc (0 : ℝ) 1)
    {r : Spine.Rte} (hr : r ∈ routes 0 Spine.insertions Spine.initial) (u : Spine.Slots r)
    (z : LongList) (hz : z.2 ≤ z.1) (y : Level) (ha : r.allowed (Spine.assign d b h r u z y)) :
    (r.tree.retimeClocks (Spine.assign d b h r u z y)).forward 0 := by
  let σ := Spine.assign d b h r u z y
  have hq : σ (Spine.stamp 0) = z.2 := by simp [σ, Spine.assign]
  have ht : σ (Spine.stamp 1) = Spine.clockAt d b h z := by simp [σ, Spine.assign, stamp_eq]
  apply CompactTree.forward_mono (show (0 : Level) ≤ σ 0 from (σ 0).property.1)
  apply forward_route σ 0 Spine.insertions hr _ ha
  rw [initial_shape]
  change σ 0 ≤ σ (Spine.stamp 0) ∧ True ∧ True ∧
    ((σ (Spine.stamp 0) ≤ σ (Spine.stamp 1) ∧ True ∧ True ∧ True) ∧ True)
  rw [hq, ht]
  refine ⟨?_, trivial, trivial, ⟨clock_lower d z hz b h hh, trivial, trivial, trivial⟩, trivial⟩
  have h0f : (0 : Level) ∉ r.freeSlots := fun hmem => by
    obtain ⟨j, eq⟩ := route_slot_stamp hr hmem
    exact (stamp_pos j).ne' eq.symm
  by_cases he : Spine.split r = 0
  · have hf := (r.tree.sharedLevel_cases (endpoint false) (endpoint true)).resolve_left
      (show Spine.split r ≠ 1 by rw [he]; exact zero_ne_one)
    rcases route_clock_mem hr hf with hmem | hmem | hmem
    · exact (h0f (he ▸ hmem)).elim
    · exact ((stamp_pos 0).ne' (hmem.symm.trans he)).elim
    · exact ((stamp_pos 1).ne' (hmem.symm.trans he)).elim
  · simp [σ, Spine.assign, (stamp_pos 0).ne, (stamp_pos 1).ne, Ne.symm he,
      Spine.outerSlots, h0f]

private theorem trim_mem {X : Type} (keep : X → Prop) {T U : CompactTree X}
    (hU : T.trimKeep keep = some U) {x : X} (hx : keep x) : x ∈ U.labels ↔ x ∈ T.labels := by
  have h := T.trimKeep_labels keep
  rw [hU, Option.elim_some] at h
  simp [h, hx]

mutual
  private theorem trim_level {X : Type} (keep : X → Prop) (x y : X) (hx : keep x) (hy : keep y)
      (T U : CompactTree X) (hU : T.trimKeep keep = some U) (hxt : x ∈ T.labels)
      (hyt : y ∈ T.labels) : T.sharedLevel x y = U.sharedLevel x y := by
    cases T with
    | leaf A =>
      simp only [CompactTree.trimKeep] at hU
      split at hU
      · contradiction
      · cases hU
        rfl
    | fork p ts =>
      have h := trim_forest_level keep x y hx hy p ts
      rw [CompactTree.trimKeep] at hU
      cases hf : ts.trimKeep keep with
      | nil => simp [hf] at hU
      | cons V vs =>
        rw [hf] at h hU
        cases vs with
        | nil =>
          have hl := ts.trimKeep_labels keep
          rw [hf, forestLabels, forestLabels, add_zero] at hl
          have hxv : x ∈ V.labels := hl.symm ▸ Multiset.mem_filter.mpr ⟨hxt, hx⟩
          have hyv : y ∈ V.labels := hl.symm ▸ Multiset.mem_filter.mpr ⟨hyt, hy⟩
          have hUV : U = V := Option.some.inj hU.symm
          rw [hUV]
          simpa only [sharedLevel, sharedLevelForest, hxv, hyv, and_self, ite_true] using h
        | cons W ws =>
          cases hU
          exact h
  termination_by structural T

  private theorem trim_forest_level {X : Type} (keep : X → Prop) (x y : X) (hx : keep x) (hy : keep y)
      (p : Level) (P : CompactForest X) :
      sharedLevelForest x y p P = sharedLevelForest x y p (P.trimKeep keep) := by
    cases P with
    | nil => rfl
    | cons T P =>
      have ih := trim_forest_level keep x y hx hy p P
      rw [CompactForest.trimKeep]
      cases hT : T.trimKeep keep with
      | none =>
        have hn : x ∉ T.labels := fun ht => by
          have hf : x ∈ T.labels.filter keep := Multiset.mem_filter.mpr ⟨ht, hx⟩
          rw [T.trimKeep_none_label_filter keep hT] at hf
          exact Multiset.notMem_zero x hf
        simpa only [sharedLevelForest, hn, false_and, ite_false] using ih
      | some V =>
        simp only [sharedLevelForest, trim_mem keep hT hx, trim_mem keep hT hy]
        split
        · exact trim_level keep x y hx hy T V hT ‹_ ∧ _›.1 ‹_ ∧ _›.2
        · exact ih
  termination_by structural P
end

mutual
  private theorem trim_reduced {X : Type} (keep : X → Prop) (T U : CompactTree X)
      (hU : T.trimKeep keep = some U) : U.Reduced ∧ U.windowForks univ ≤ T.windowForks univ := by
    cases T with
    | leaf A =>
      simp only [CompactTree.trimKeep] at hU
      split at hU
      · contradiction
      · cases hU
        exact ⟨‹A.filter keep ≠ 0›, le_rfl⟩
    | fork p P =>
      obtain ⟨hR, hL⟩ := trim_forest_reduced keep P
      rw [CompactTree.trimKeep] at hU
      cases hP : P.trimKeep keep with
      | nil => simp [hP] at hU
      | cons V vs =>
        rw [hP] at hU hR hL
        cases vs with
        | nil =>
          cases hU
          refine ⟨hR.1, ?_⟩
          simp only [CompactForest.windowForks, add_zero] at hL
          simpa only [windowForks, Set.mem_univ, ite_true] using hL.trans (Multiset.le_cons_self _ _)
        | cons W ws =>
          cases hU
          exact ⟨⟨by simp [CompactForest.length]; omega, hR⟩, by
            simpa only [windowForks, Set.mem_univ, ite_true] using Multiset.cons_le_cons p hL⟩
  termination_by structural T

  private theorem trim_forest_reduced {X : Type} (keep : X → Prop) (P : CompactForest X) :
      ReducedForest (P.trimKeep keep) ∧ (P.trimKeep keep).windowForks univ ≤ P.windowForks univ := by
    cases P with
    | nil => exact ⟨trivial, le_rfl⟩
    | cons T P =>
      obtain ⟨hR, hL⟩ := trim_forest_reduced keep P
      rw [CompactForest.trimKeep]
      cases hT : T.trimKeep keep with
      | none => exact ⟨hR, hL.trans (le_add_of_nonneg_left (Multiset.zero_le _))⟩
      | some V =>
        obtain ⟨hV, hNV⟩ := trim_reduced keep T V hT
        exact ⟨⟨hV, hR⟩, add_le_add hNV hL⟩
  termination_by structural P
end

private theorem slot_distinct {X : Type} (S : Heat.Spine X) (T : CompactTree X)
    (hn : ((S.plug T).windowForks univ).Nodup) {v : Heat.Spine.NodeSlot X} (hv : v ∈ S.slots) :
    v.1 ∉ v.2.forkNodes := by
  induction S with
  | hole => simp [Heat.Spine.slots] at hv
  | fork p L S R ih =>
    simp only [Heat.Spine.plug, windowForks, Set.mem_univ, ite_true, CompactForest.windowForks_append,
      CompactForest.windowForks, Multiset.nodup_cons, Multiset.nodup_add, Multiset.mem_add, not_or] at hn
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hv
      intro hp
      have hm (P : CompactForest X) (V : CompactTree X) (h : V ∈ P.trees) :
          V.windowForks univ ≤ P.windowForks univ := by
        induction P using CompactForest.rec (motive_1 := fun _ => True) with
        | leaf | fork => trivial
        | nil => simp [CompactForest.trees] at h
        | cons W W' _ i =>
          rcases List.mem_cons.mp h with rfl | h
          · exact le_add_of_nonneg_right (Multiset.zero_le _)
          · exact (i h).trans (le_add_of_nonneg_left (Multiset.zero_le _))
      have hW := Multiset.mem_of_le (hm (L.append R) U hU) ((U.mem_windowForks univ p).mpr ⟨trivial, hp⟩)
      rw [CompactForest.windowForks_append, Multiset.mem_add] at hW
      exact hW.elim hn.1.1 hn.1.2.2
    · exact ih hn.2.2.1.1 hv

private def chart (j : Bool) (p : Level) (q : Option Level) : Spine.Tree :=
  let S := Heat.Spine.slot p (twig (endpoint j))
  match q with
  | none => (S .hole).plug (.leaf (endpoint (!j) ::ₘ {anchor}))
  | some q => (S (Heat.Spine.slot q (twig (endpoint (!j))) .hole)).plug (.leaf {anchor})

private theorem retime_chart (j : Bool) (p : Level) (q : Option Level) (σ : Times) :
    (chart j p q).retimeClocks σ = chart j (σ p) (q.map σ) := by
  cases q <;> rfl

private theorem chart_labels (j : Bool) (p : Level) (q : Option Level) :
    (chart j p q).labels = selected.val := by
  cases j <;> cases q <;> simp [chart, Heat.Spine.plug, CompactForest.append,
    labels, forestLabels, twig, selected, Spine.pairOnly, mark] <;>
    simp only [← Multiset.singleton_add] <;> ac_rfl

private theorem chart_level (j : Bool) (p : Level) (q : Option Level) :
    (chart j p q).sharedLevel (endpoint false) (endpoint true) = p := by
  cases j <;> cases q <;> simp [chart, Heat.Spine.plug, CompactForest.append, sharedLevel,
    sharedLevelForest, labels, forestLabels, twig, mark]

private theorem reduced_append {X : Type} (L R : CompactForest X) :
    ReducedForest (L.append R) ↔ ReducedForest L ∧ ReducedForest R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf | fork => trivial
  | nil => simp [CompactForest.append, ReducedForest]
  | cons T P _ ih => simp [CompactForest.append, ReducedForest, ih, and_assoc]

private theorem slot_reduced {X : Type} (S : Heat.Spine X) (T : CompactTree X)
    (hT : (S.plug T).Reduced) (v : Heat.Spine.NodeSlot X) (hv : v ∈ S.slots) : v.2.Reduced := by
  induction S with
  | hole => simp [Heat.Spine.slots] at hv
  | fork p L S R ih =>
    have h := (reduced_append L (.cons (S.plug T) R)).mp hT.2
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hv
      exact CompactForest.reduced_of_mem_trees ((reduced_append L R).mpr ⟨h.1, h.2.2⟩) hV
    · exact ih h.2.1 hv

private theorem chart_of_trim (U : Spine.Tree) (hr : U.Reduced) (hl : U.labels = selected.val)
    (hs : ¬U.shareLeaf (endpoint false) (endpoint true))
    (hn : (U.windowForks univ).Nodup) (hTop : ∀ p ∈ U.forkNodes, p < 1) (hp : Spine.onPath ⟨[], U⟩) :
    ∃ (j : Bool) (q : Option Level), Rearranged U (chart j (U.sharedLevel (endpoint false) (endpoint true)) q) ∧
      ∀ t ∈ q, t ∈ U.forkNodes := by
  have hL : U.labels = anchor ::ₘ endpoint false ::ₘ endpoint true ::ₘ 0 := by
    rw [hl]
    simp [selected, Spine.pairOnly, mark]
  have hNd := hl.symm ▸ selected.nodup
  obtain ⟨S, A, hU, hA⟩ := U.pivot_spine anchor (by rw [hL]; simp)
  let l := S.slots
  have hR := S.rearranged_slots (.leaf A) (hU ▸ hr)
  have he : Rearranged U ((Heat.Spine.ofSlots l).plug (.leaf A)) := hU.symm ▸ hR
  let B := A.erase anchor
  have hBA : anchor ::ₘ B = A := Multiset.cons_erase hA
  have hL' : Heat.Spine.slotsMarks l + B = endpoint false ::ₘ endpoint true ::ₘ 0 := by
    have h := hU ▸ hL
    rw [Heat.Spine.plug_labels, CompactTree.labels, ← Heat.Spine.slots_labels S, ← hBA,
      Multiset.add_cons, Multiset.cons_inj_right] at h
    exact h
  have hr' := slot_reduced S (.leaf A) (hU ▸ hr)
  have hSub : B ≤ endpoint false ::ₘ endpoint true ::ₘ 0 :=
    hL' ▸ le_add_of_nonneg_left (Multiset.zero_le (Heat.Spine.slotsMarks l))
  have hnot : ¬(endpoint false ∈ A ∧ endpoint true ∈ A) := fun hh =>
    hs (hU.symm ▸ Heat.Spine.plug_share_of (S := S) (T := .leaf A) hh)
  have hB : B.card ≤ 1 := by
    by_contra! hh
    have e := Multiset.eq_of_le_of_card_le hSub (by simp; omega)
    apply hnot
    rw [← hBA, e]
    simp
  by_cases hB0 : B = 0
  · have hA' : A = {anchor} := by rw [← hBA, hB0]; rfl
    have hL'' : Heat.Spine.slotsMarks l = endpoint false ::ₘ endpoint true ::ₘ 0 := by
      simpa only [hB0, add_zero] using hL'
    rcases Heat.Spine.slotsMarks_two l hr' hL'' with ⟨t, V, hv, hV⟩ | ⟨p, q, hv | hv⟩
    · have e := he
      rw [hv, hA'] at e
      have hnotA : anchor ∉ V.labels := by simp [hV, mark]
      have hlev (b : Bool) : U.sharedLevel (endpoint b) anchor = t := by
        rw [e.level _ _ hNd]
        change ((Heat.Spine.slot t V .hole).plug (twig anchor)).sharedLevel (endpoint b) anchor = t
        cases b <;> simp [Heat.Spine.slot_level, hnotA, twig, labels, mark]
      have ht : U.sharedLevel (endpoint false) (endpoint true) = t := by
        obtain ⟨b, hb⟩ := hp
        exact hb.symm.trans (hlev b)
      have htV : V.sharedLevel (endpoint false) (endpoint true) = t := by
        rw [e.level _ _ hNd] at ht
        simpa [Heat.Spine.ofSlots, Heat.Spine.slot_level, labels, hV, mark] using ht
      have hv' : (t, V) ∈ S.slots := by change _ ∈ l; rw [hv]; simp
      have htLt : t < 1 := hTop _ (hU.symm ▸ Heat.Spine.slot_time_mem (T := .leaf A) hv')
      have htm := (V.sharedLevel_cases (endpoint false) (endpoint true)).resolve_left
        (htV.trans_ne htLt.ne)
      have hnV := slot_distinct S (.leaf A) (hU ▸ hn) hv'
      exact False.elim (hnV (htV ▸ htm))
    · have e : Rearranged U (chart false p (some q)) := by
        simpa only [hv, hA', chart, Heat.Spine.ofSlots, Bool.not_false] using he
      have ep := (e.level _ _ hNd).trans (chart_level false p (some q))
      refine ⟨false, some q, ep.symm ▸ e, ?_⟩
      intro t ht
      cases ht
      exact hU.symm ▸ Heat.Spine.slot_time_mem (S := S) (T := .leaf A)
        (v := (q, twig (endpoint true))) (by change _ ∈ l; rw [hv]; simp)
    · have e : Rearranged U (chart true q (some p)) := by
        simpa only [hv, hA', chart, Heat.Spine.ofSlots, Bool.not_true] using he
      have ep := (e.level _ _ hNd).trans (chart_level true q (some p))
      refine ⟨true, some p, ep.symm ▸ e, ?_⟩
      intro t ht
      cases ht
      exact hU.symm ▸ Heat.Spine.slot_time_mem (S := S) (T := .leaf A)
        (v := (p, twig (endpoint false))) (by change _ ∈ l; rw [hv]; simp)
  · obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp (le_antisymm hB (Multiset.card_pos.mpr hB0))
    have hmem := Multiset.mem_of_le hSub (show x ∈ B by rw [hx]; simp)
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
    rcases hmem with rfl | rfl
    · have hA' : A = endpoint false ::ₘ {anchor} := by rw [← hBA, hx]; exact Multiset.cons_swap ..
      have hs : Heat.Spine.slotsMarks l = {endpoint true} := by
        rw [hx, add_comm] at hL'
        simpa only [Multiset.singleton_add, Multiset.cons_inj_right, Multiset.cons_zero] using hL'
      obtain ⟨p, hp⟩ := Heat.Spine.slotsMarks_singleton l hr' _ hs
      have e : Rearranged U (chart true p none) := by
        simpa only [hp, hA', chart, Heat.Spine.ofSlots, Bool.not_true] using he
      exact ⟨true, none, ((e.level _ _ hNd).trans (chart_level true p none)).symm ▸ e, by simp⟩
    · have hA' : A = endpoint true ::ₘ {anchor} := by rw [← hBA, hx]; exact Multiset.cons_swap ..
      have hs : Heat.Spine.slotsMarks l = {endpoint false} := by
        rw [hx, add_comm, Multiset.cons_swap (endpoint false) (endpoint true)] at hL'
        simpa only [Multiset.singleton_add, Multiset.cons_inj_right, Multiset.cons_zero] using hL'
      obtain ⟨p, hp⟩ := Heat.Spine.slotsMarks_singleton l hr' _ hs
      have e : Rearranged U (chart false p none) := by
        simpa only [hp, hA', chart, Heat.Spine.ofSlots, Bool.not_false] using he
      exact ⟨false, none, ((e.level _ _ hNd).trans (chart_level false p none)).symm ▸ e, by simp⟩

private theorem forward_append {X : Type} (p : Level) (L R : CompactForest X) :
    (L.append R).forward p ↔ L.forward p ∧ R.forward p :=
  Heat.Spine.forestClockOrdered_shape_append p L R

private theorem rearranged_forward {X : Type} {T U : CompactTree X} (h : Rearranged T U) (a : Level) :
    T.forward a ↔ U.forward a := by
  induction h generalizing a with
  | refl => rfl
  | symm _ ih => exact (ih a).symm
  | trans _ _ ih ih' => exact (ih a).trans (ih' a)
  | @inside p L R T U h ih =>
    change (a ≤ p ∧ (L.append (.cons T R)).forward p) ↔ (a ≤ p ∧ (L.append (.cons U R)).forward p)
    rw [forward_append, forward_append]
    change (a ≤ p ∧ L.forward p ∧ T.forward p ∧ R.forward p) ↔ (a ≤ p ∧ L.forward p ∧ U.forward p ∧ R.forward p)
    rw [ih]
  | swap p L A B R =>
    change (a ≤ p ∧ (L.append (A.append (B.append R))).forward p) ↔
      (a ≤ p ∧ (L.append (B.append (A.append R))).forward p)
    simp only [forward_append]
    tauto
  | flat p L B R =>
    change (a ≤ p ∧ (L.append (.cons (.fork p B) R)).forward p) ↔ (a ≤ p ∧ (L.append (B.append R)).forward p)
    simp only [forward_append]
    change (a ≤ p ∧ L.forward p ∧ (p ≤ p ∧ B.forward p) ∧ R.forward p) ↔
      (a ≤ p ∧ L.forward p ∧ B.forward p ∧ R.forward p)
    simp

private theorem prune_route {r : Spine.Rte} (hr : r ∈ routes 0 Spine.insertions Spine.initial)
    (hlive : Spine.live r) (hpath : Spine.onPath r) :
    ∃ U j q, r.tree.trimKeep (fun x => x ∈ selected) = some U ∧
      Rearranged U (chart j (Spine.split r) q) ∧ ∀ t ∈ q, t ∈ r.tree.forkNodes := by
  let keep := fun x => x ∈ selected
  obtain ⟨hn, hl⟩ := route_labels hr
  have hM (x : Spine.N) : x ∈ selected → x ∈ r.tree.labels := hl x
  have hA : keep anchor := by simp [keep]
  have hX (b : Bool) : keep (endpoint b) := by cases b <;> simp [keep, Spine.pairOnly]
  obtain ⟨U, hU⟩ := keep_member keep anchor hA r.tree (hM _ hA)
  have hL := r.tree.trimKeep_labels keep
  rw [hU, Option.elim_some] at hL
  let inst : DecidablePred keep := fun a => Classical.propDecidable (keep a)
  have hLab : U.labels = selected.val := by
    apply Multiset.Nodup.ext (hL.symm ▸ @Multiset.Nodup.filter _ keep inst r.tree.labels hn) selected.nodup |>.mpr
    intro x
    rw [hL, @Multiset.mem_filter _ keep inst, Finset.mem_val]
    exact ⟨And.right, fun h => ⟨hl _ h, h⟩⟩
  obtain ⟨hR, hW⟩ := trim_reduced keep r.tree U hU
  have hNode (p : Level) (hp : p ∈ U.forkNodes) : p ∈ r.tree.forkNodes :=
    ((r.tree.mem_windowForks univ p).mp (Multiset.mem_of_le hW ((U.mem_windowForks univ p).mpr ⟨trivial, hp⟩))).2
  have hnW := route_unique_clocks unused_initial hr (by
    rw [initial_shape]
    simp [windowForks, CompactForest.windowForks, twig, stamp_eq])
  have hs : Spine.split r ∈ r.tree.forkNodes :=
    CompactTree.sharedLevel_mem hn (hl _ (hX false)) (hl _ (hX true)) hlive.1
  have hsplit : U.sharedLevel (endpoint false) (endpoint true) = Spine.split r :=
    (trim_level keep _ _ (hX false) (hX true) r.tree U hU (hl _ (hX false)) (hl _ (hX true))).symm
  have hS : ¬U.shareLeaf (endpoint false) (endpoint true) := fun h =>
    (route_clock_lt_top hr hs).ne (hsplit.symm.trans (U.sharedLevel_eq_one_of_share _ _ (hLab.symm ▸ selected.nodup) h))
  have hP : Spine.onPath ⟨[], U⟩ := by
    obtain ⟨b, hb⟩ := hpath
    exact ⟨b, (trim_level keep _ _ (hX b) hA r.tree U hU (hl _ (hX b)) (hl _ hA)).symm.trans
      (hb.trans hsplit.symm)⟩
  obtain ⟨j, q, hC, hq⟩ := chart_of_trim U hR hLab hS (Multiset.nodup_of_le hW hnW)
    (fun t ht => route_clock_lt_top hr (hNode t ht)) hP
  exact ⟨U, j, q, hU, hsplit ▸ hC, fun t ht => hNode t (hq t ht)⟩

private def multiplier (d : Row) (b : Bool) (z : LongList) (a : ℝ × ℝ) : ℝ :=
  Spine.test d b z a.1 a.2 - (if b then 0 else clipMeanAt d.D d.H z.2)

private theorem multiplier_continuous (d : Row) (b : Bool) (z : LongList) :
    Continuous (multiplier d b z) := by
  change Continuous (fun a : ℝ × ℝ => multiplier d b z a)
  cases b <;> simp only [multiplier, Spine.test, Bool.false_eq_true, ite_false, ite_true, SKUpper.clip] <;> fun_prop

private theorem multiplier_bound (d : Row) (b : Bool) (z : LongList) :
    ∃ C : ℝ, ∀ a : ℝ × ℝ, ‖a.1‖ ≤ 2 → ‖a.2‖ ≤ 2 → ‖multiplier d b z a‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2)).exists_bound_of_continuousOn
    (multiplier_continuous d b z).continuousOn
  exact ⟨C, fun a h₁ h₂ => hC a ⟨abs_le.mp (by simpa only [Real.norm_eq_abs] using h₁),
    abs_le.mp (by simpa only [Real.norm_eq_abs] using h₂)⟩⟩

private def nativeMultiplier (d : Row) (b : Bool) (z : LongList)
    (ω : AnisotropicDisorderBrownianSample d.D.N) :=
  multiplier d b z (anchorPredictor d.D d.ht.1 z.2 ω, anchorPredictor d.D d.ht.1 z.1 ω)

private def pathMultiplier (d : Row) (b : Bool) (z : LongList) (ω : Sample d.D) :=
  multiplier d b z (centeredSelf d.D z.2 ω, centeredSelf d.D z.1 ω)

private theorem pathMultiplier_measurable (d : Row) (b : Bool) (z : LongList) :
    Measurable (pathMultiplier d b z) := by
  have h (p : Level) : Measurable (centeredSelf d.D p) :=
    (measurable_vectorSelfOverlap _ _ _ _ p).sub_const _
  exact (multiplier_continuous d b z).measurable.comp ((h z.2).prodMk (h z.1))

private theorem physical_prob (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability _ _ _ _ _

private theorem side_integral (d : Row) (b : Bool) (z : LongList) (S : Heat.Spine Spine.N)
    (A : Multiset Spine.N) (hS : S.sideOrdered)
    (F : Assignment (Configuration d.D.N) Spine.pairOnly → ℝ)
    (hc : ∀ x ∈ Spine.pairOnly, @Multiset.count Spine.N (Classical.decEq _) x (S.plug (.leaf A)).labels = 1) :
    S.anchoredNamed (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s A Spine.pairOnly F
      (nativeMultiplier d b z) =
    ∫ ω : Sample d.D, pathMultiplier d b z ω * (∫ v,
      F (readNames Spine.pairOnly (S.sideSpinShape A) (S.readPhysicalLeaf d.D A (ω, v)))
        ∂S.trialSideKernel d.D ω) ∂physicalLaw d.D := by
  let D := d.D
  let M := Spine.pairOnly
  let t := d.ht.1
  let K := S.trialSideKernel D
  let μ := S.sideSpinLaw (trialCompleted D t) D.profile.val D.s
  let _ := S.trialSideKernel_markov D
  let _ := physical_prob D
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  let f (ω : Sample D × Heat.Spine.SideOutcome D.N S) :=
    F (readNames M (S.sideSpinShape A) (S.readPhysicalLeaf D A ω))
  let g (ω : Sample D × Heat.Spine.SideOutcome D.N S) := pathMultiplier d b z ω.1 * f ω
  have hfm : Measurable f := (measurable_of_finite
    (fun v : Outcome (Configuration D.N) (S.sideSpinShape A) => F (readNames M _ v))).comp
      (S.readPhysicalLeaf_measurable D A)
  have hgm : Measurable g := ((pathMultiplier_measurable d b z).comp measurable_fst).mul hfm
  obtain ⟨C, hC⟩ := multiplier_bound d b z
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0) (by norm_num) (by norm_num))
  have hWi (ω) : ‖nativeMultiplier d b z ω‖ ≤ C :=
    hC _ (anchorPredictor_bound D t z.2 ω) (anchorPredictor_bound D t z.1 ω)
  have hWm : Measurable (nativeMultiplier d b z) := (multiplier_continuous d b z).measurable.comp
    ((anchorPredictor_measurable D t z.2).prodMk (anchorPredictor_measurable D t z.1))
  let B := ∑ v : Outcome (Configuration D.N) (S.sideSpinShape A), ‖F (readNames M _ v)‖
  have hf (ω) : ‖f ω‖ ≤ B := Finset.single_le_sum
    (f := fun v => ‖F (readNames M (S.sideSpinShape A) v)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (S.readPhysicalLeaf D A ω))
  have hi : Integrable g (physicalLaw D ⊗ₘ K) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (C * B) (.of_forall fun ω => ?_)
    have hm (p : Level) : ‖centeredSelf D p ω.1‖ ≤ 2 := by
      rw [Real.norm_eq_abs]
      exact (actualCenteredSelf_abs_le D p ω.1).trans (by norm_num)
    exact (norm_mul _ _).trans_le (mul_le_mul (hC _ (hm z.2) (hm z.1)) (hf ω) (norm_nonneg _) hC0)
  have hp := S.trialSideSpinLaw_compression D t K (.of_forall (S.trialSideKernel_completed D t hS))
  have hmap : Measurable (Prod.map (standardSKMarkedCompression (n := D.N))
      (id : Heat.Spine.SideOutcome D.N S → Heat.Spine.SideOutcome D.N S)) :=
    measurable_standardSKMarkedCompression.prodMap measurable_id
  rw [S.anchoredNamed_sideLaw _ _ _ A M F _ hWm hWi hc]
  calc
    _ = ∫ ω, g (Prod.map standardSKMarkedCompression id ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [anchoredPredictor_eq_path D t z.2 S, anchoredPredictor_eq_path D t z.1 S] with ω h₂ h₁
      change anchorPredictor D t z.2 ω.1.1 = centeredSelf D z.2 (standardSKMarkedCompression ω.1) at h₂
      change anchorPredictor D t z.1 ω.1.1 = centeredSelf D z.1 (standardSKMarkedCompression ω.1) at h₁
      change multiplier d b z (anchorPredictor D t z.2 ω.1.1, anchorPredictor D t z.1 ω.1.1) * _ =
        multiplier d b z (centeredSelf D z.2 (standardSKMarkedCompression ω.1),
          centeredSelf D z.1 (standardSKMarkedCompression ω.1)) * _
      rw [h₂, h₁]
      rfl
    _ = ∫ ω, g ω ∂(physicalLaw D ⊗ₘ K) := by
      rw [← integral_map hmap.aemeasurable hgm.aestronglyMeasurable, hp]
    _ = _ := by
      rw [Measure.integral_compProd hi]
      simp only [g, f, integral_const_mul]
      rfl

private def overlapTest (D : Trial) (p : Level) (a : Assignment (Configuration D.N) Spine.pairOnly) : ℝ :=
  centeredDrawOverlap D p (readAssignment a (endpoint false), readAssignment a (endpoint true))

private theorem overlapTest_comm (D : Trial) (p : Level) (a : Assignment (Configuration D.N) Spine.pairOnly)
    (j : Bool) : overlapTest D p a = QuantitativePaper.overlap D.N (readAssignment a (endpoint j))
      (readAssignment a (endpoint (!j))) - expectedSelfOverlap D p := by
  cases j
  · rfl
  · unfold overlapTest centeredDrawOverlap
    rw [← Path.spin_overlap, ← Path.spin_overlap, real_inner_comm]
    rfl

private def overlapField (D : Trial) (p : Level) (q : Option Level) (ω : Sample D) : ℝ :=
  ⟪Path.x D p ω, q.elim (Path.spin D ω) (fun q => Path.x D q ω)⟫_ℝ - expectedSelfOverlap D p

private theorem overlapField_measurable (D : Trial) (p : Level) (q : Option Level) :
    Measurable (overlapField D p q) := by
  have h : overlapField D p q = fun ω => fieldOverlap D q (some p) ω - expectedSelfOverlap D p := by
    funext ω
    cases q with
    | none =>
      have he : fieldOverlap D none (some p) ω - fieldOverlap D (some p) (some p) ω =
          ⟪Path.x D p ω, Path.spin D ω - Path.x D p ω⟫_ℝ := fieldOverlap_direction D p p ω
      have he' : fieldOverlap D (some p) (some p) ω = ⟪Path.x D p ω, Path.x D p ω⟫_ℝ :=
        fieldOverlap_mean_inner D p p ω
      rw [inner_sub_right] at he
      change ⟪Path.x D p ω, Path.spin D ω⟫_ℝ - _ = _
      linarith only [he, he']
    | some q =>
      exact congrArg (· - expectedSelfOverlap D p)
        (((fieldOverlap_comm D (some q) (some p) ω).trans (fieldOverlap_mean_inner D p q ω)).symm)
  rw [h]
  exact (fieldOverlap_measurable D _ _).sub_const _

private theorem draw_inner (D : Trial) (p : Level) (ω : Path.Point D)
    (v : EuclideanSpace ℝ (Fin D.N))
    (hv : (∫ σ, Path.unitSpin D σ ∂Path.draw D p ω) = Path.x D p ω) (c : ℝ) :
    (∫ σ, ⟪v, Path.unitSpin D σ⟫_ℝ - c ∂Path.draw D p ω) = ⟪v, Path.x D p ω⟫_ℝ - c := by
  have h := (innerSL ℝ v).integral_comp_comm (μ := Path.draw D p ω) (φ := Path.unitSpin D) Integrable.of_finite
  change (∫ σ, ⟪v, Path.unitSpin D σ⟫_ℝ ∂Path.draw D p ω) = _ at h
  rw [integral_sub Integrable.of_finite (integrable_const _), h, integral_const, probReal_univ, one_smul]
  exact congrArg (fun x => ⟪v, x⟫_ℝ - c) hv

private theorem side_two_overlap (d : Row) (b : Bool) (z : LongList) (j : Bool) (p q : Level)
    (hpq : p ≤ q) :
    clippedAnchorNamed (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s anchor (chart j p (some q))
      Spine.pairOnly (overlapTest d.D p) (nativeMultiplier d b z) =
      ∫ ω, pathMultiplier d b z ω * overlapField d.D p (some q) ω ∂Path.law d.D := by
  let D := d.D
  let t := d.ht.1
  let x := endpoint j
  let y := endpoint (!j)
  let A : Multiset Spine.N := {anchor}
  let S := Heat.Spine.twoSlots p q (twig x) (twig y)
  let T := chart j p (some q)
  have hT : T = S.plug (.leaf A) := rfl
  have hd : T.labels.Nodup := (chart_labels j p _).symm ▸ selected.nodup
  have hc (m : Spine.N) (hm : m ∈ Spine.pairOnly) :
      @Multiset.count Spine.N (Classical.decEq _) m (S.plug (.leaf A)).labels = 1 := by
    rw [← hT]
    refine @Multiset.count_eq_one_of_mem Spine.N (Classical.decEq _) m T.labels hd ?_
    rw [show T.labels = selected.val from chart_labels j p _, Finset.mem_val]
    exact Finset.mem_insert_of_mem hm
  have ha : anchor ∈ T.labels := by rw [chart_labels, Finset.mem_val]; simp
  have ho : T.forward 0 := ⟨p.property.1, ⟨hpq, trivial, trivial, trivial⟩, trivial, trivial⟩
  have hFocus := S.focus_plug anchor A (by simp [A]) (S.omitsOutside_of_plug_nodup (.leaf A) (hT ▸ hd) (by simp [A, labels]))
  rw [clippedAnchorNamed_eq _ _ _ _ T ho _ _ _ hd ha, hT, CompactTree.anchoredNamed, hFocus, Option.elim_some,
    side_integral d b z S A (by trivial) _ hc]
  let f (ω : Sample D) := pathMultiplier d b z ω
  let c := expectedSelfOverlap D p
  have hm : Measurable (fun ω : Sample D => f ω * overlapField D p (some q) ω) :=
    (pathMultiplier_measurable d b z).mul (overlapField_measurable D p (some q))
  rw [Energy.integral_measure_completion _ _ hm]
  have hx : x ∈ Spine.pairOnly := by cases j <;> simp [x, Spine.pairOnly]
  have hy : y ∈ Spine.pairOnly := by cases j <;> simp [y, Spine.pairOnly]
  have hxT : x ∈ (twig x).labels := by simp [twig, labels]
  have hyT : y ∈ (twig y).labels := by simp [twig, labels]
  apply integral_congr_ae
  filter_upwards [Energy.drawUnitSpin_eq_x D t p, Energy.drawUnitSpin_eq_x D t q] with ω hp' hq'
  change (∫ σ, Path.unitSpin D σ ∂Path.draw D p ω) = Path.x D p ω at hp'
  change (∫ σ, Path.unitSpin D σ ∂Path.draw D q ω) = Path.x D q ω at hq'
  congr 1
  have he (v : Heat.Spine.SideOutcome D.N S) :
      overlapTest D p (readNames Spine.pairOnly (S.sideSpinShape A) (S.readPhysicalLeaf D A (ω,v))) =
        QuantitativePaper.overlap D.N (Heat.Spine.slotOneRead D p q (twig x) (twig y) v)
          (Heat.Spine.slotTwoRead D p q (twig x) (twig y) v) - c := by
    rw [overlapTest_comm D p _ j]
    have h₁ := (Heat.Spine.readSlot_one D p q (twig x) (twig y) A _ x hx hxT (hc x hx) ω v).trans
      (Heat.Spine.readTwig x (Heat.Spine.slotOneRead D p q (twig x) (twig y) v))
    have h₂ := (Heat.Spine.readSlot_two D p q (twig x) (twig y) A _ y hy hyT (hc y hy) ω v).trans
      (Heat.Spine.readTwig y (Heat.Spine.slotTwoRead D p q (twig x) (twig y) v))
    exact congrArg₂ (fun σ τ => QuantitativePaper.overlap D.N σ τ - c) h₁ h₂
  refine (integral_congr_ae (.of_forall he)).trans ?_
  erw [Heat.Spine.twoSlots_kernel_integral D p q (twig x) (twig y) ω
    (fun σ τ => QuantitativePaper.overlap D.N σ τ - c), Heat.Spine.trialSlot_twig, Heat.Spine.trialSlot_twig]
  change (∫ σ, ∫ τ, QuantitativePaper.overlap D.N σ τ - c ∂Path.draw D q ω ∂Path.draw D p ω) = _
  calc
    _ = ∫ σ, ⟪Path.x D q ω, Path.unitSpin D σ⟫_ℝ - c ∂Path.draw D p ω := by
      apply integral_congr_ae (.of_forall fun σ => ?_)
      simp_rw [← Path.spin_overlap D]
      rw [draw_inner D q ω _ hq' c, real_inner_comm]
    _ = _ := (draw_inner D p ω _ hp' c).trans (by
      change ⟪Path.x D q ω, Path.x D p ω⟫_ℝ - c = ⟪Path.x D p ω, Path.x D q ω⟫_ℝ - c
      rw [real_inner_comm])

private theorem side_terminal_overlap (d : Row) (b : Bool) (z : LongList) (j : Bool) (p : Level) :
    clippedAnchorNamed (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s anchor (chart j p none)
      Spine.pairOnly (overlapTest d.D p) (nativeMultiplier d b z) =
      ∫ ω, pathMultiplier d b z ω * overlapField d.D p none ω ∂Path.law d.D := by
  let D := d.D
  let t := d.ht.1
  let x := endpoint j
  let y := endpoint (!j)
  let A : Multiset Spine.N := y ::ₘ {anchor}
  let S := Heat.Spine.slot p (twig x) .hole
  let T := chart j p none
  have hT : T = S.plug (.leaf A) := rfl
  have hd : T.labels.Nodup := (chart_labels j p _).symm ▸ selected.nodup
  have hc (m : Spine.N) (hm : m ∈ Spine.pairOnly) :
      @Multiset.count Spine.N (Classical.decEq _) m (S.plug (.leaf A)).labels = 1 := by
    rw [← hT]
    refine @Multiset.count_eq_one_of_mem Spine.N (Classical.decEq _) m T.labels hd ?_
    rw [show T.labels = selected.val from chart_labels j p _, Finset.mem_val]
    exact Finset.mem_insert_of_mem hm
  have ha : anchor ∈ T.labels := by rw [chart_labels, Finset.mem_val]; simp
  have ho : T.forward 0 := ⟨p.property.1, trivial, trivial, trivial⟩
  have hFocus := S.focus_plug anchor A (by simp [A]) (S.omitsOutside_of_plug_nodup (.leaf A) (hT ▸ hd) (by simp [A, labels]))
  rw [clippedAnchorNamed_eq _ _ _ _ T ho _ _ _ hd ha, hT, CompactTree.anchoredNamed, hFocus, Option.elim_some,
    side_integral d b z S A (by trivial) _ hc]
  let f (ω : Sample D) := pathMultiplier d b z ω
  let c := expectedSelfOverlap D p
  have hm : Measurable (fun ω : Sample D => f ω * overlapField D p none ω) :=
    (pathMultiplier_measurable d b z).mul (overlapField_measurable D p none)
  rw [Energy.integral_measure_completion _ _ hm]
  have hx : x ∈ Spine.pairOnly := by cases j <;> simp [x, Spine.pairOnly]
  have hy : y ∈ Spine.pairOnly := by cases j <;> simp [y, Spine.pairOnly]
  have hyn : y ∈ A := by simp [A]
  apply integral_congr_ae
  filter_upwards [Energy.drawUnitSpin_eq_x D t p] with ω hp'
  change (∫ σ, Path.unitSpin D σ ∂Path.draw D p ω) = Path.x D p ω at hp'
  congr 1
  have he (v : Heat.Spine.SideOutcome D.N S) :
      overlapTest D p (readNames Spine.pairOnly (S.sideSpinShape A) (S.readPhysicalLeaf D A (ω,v))) =
        QuantitativePaper.overlap D.N v.2.1.1 ω.2 - c := by
    rw [overlapTest_comm D p _ j, S.readPhysicalLeaf_pivot D A _ y hy hyn (hc y hy), read_mem _ hx]
    have hcount : @Multiset.count Spine.N (Classical.decEq _) x (shapeLabels (S.sideSpinShape A)) ≤ 1 := by
      rw [S.sideSpinShape_labels, hc x hx]
    change QuantitativePaper.overlap D.N
      (readName (S.sideSpinShape A) (S.readPhysicalLeaf D A (ω,v)) x) ω.2 - c = _
    exact congrArg (fun σ => QuantitativePaper.overlap D.N σ ω.2 - c)
      (readName_of_occurs _ _ _ hcount (.inl (.inr (.inl (.inl ⟨by simp, rfl⟩)))))
  refine (integral_congr_ae (.of_forall he)).trans ?_
  erw [Heat.Spine.slot_kernel_integral D p (twig x) .hole ω
    (fun σ _ => QuantitativePaper.overlap D.N σ ω.2 - c), Heat.Spine.trialSlot_twig]
  let _ := (Heat.Spine.hole : Heat.Spine Spine.N).trialSideKernel_markov D
  simp only [integral_const, probReal_univ, one_smul]
  change (∫ σ, QuantitativePaper.overlap D.N σ ω.2 - c ∂Path.draw D p ω) = _
  calc
    _ = ∫ σ, ⟪Path.spin D ω, Path.unitSpin D σ⟫_ℝ - c ∂Path.draw D p ω := by
      apply integral_congr_ae (.of_forall fun σ => ?_)
      rw [← Path.spin_overlap, real_inner_comm]
      rfl
    _ = _ := (draw_inner D p ω _ hp' c).trans (by
      change ⟪Path.spin D ω, Path.x D p ω⟫_ℝ - c = ⟪Path.x D p ω, Path.spin D ω⟫_ℝ - c
      rw [real_inner_comm])

private theorem chart_overlap (d : Row) (b : Bool) (z : LongList) (j : Bool) (p : Level)
    (q : Option Level) (ho : (chart j p q).forward 0) :
    clippedAnchorNamed (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s anchor (chart j p q)
      Spine.pairOnly (overlapTest d.D p) (nativeMultiplier d b z) =
      ∫ ω, pathMultiplier d b z ω * overlapField d.D p q ω ∂Path.law d.D := by
  cases q with
  | none => exact side_terminal_overlap d b z j p
  | some q => exact side_two_overlap d b z j p q ho.2.1.1

private theorem size_ge_two (d : Row) : 2 ≤ d.D.N := by
  have h := d.hm
  rw [d.size]
  omega

private theorem path_prob (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  let _ := physical_prob D
  unfold Path.law
  infer_instance

private theorem centeredSelf_mean_zero (d : Row) (p : Level) :
    (∫ ω, centeredSelf d.D p ω ∂Path.law d.D) = 0 := by
  let _ := path_prob d.D
  have h : Integrable (fun ω => ‖Path.x d.D p ω‖ ^ 2) (Path.law d.D) := by
    refine Integrable.of_bound ((Path.xMeas (size_ge_two d) d.ht.1 p).norm.pow_const 2).aestronglyMeasurable 1
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (Path.meanNorm d.D p ω)
  simp_rw [centeredSelf_eq_inner, real_inner_self_eq_norm_sq]
  rw [integral_sub h (integrable_const _), integral_const, probReal_univ, one_smul]
  exact sub_eq_zero.mpr (meanSize_eq_native d.D p)

private def testOffset (d : Row) (b : Bool) (z : LongList) : ℝ :=
  (∫ ω, Spine.test d b z (centeredSelf d.D z.2 ω) (centeredSelf d.D z.1 ω) ∂Path.law d.D) -
    (if b then 0 else clipMeanAt d.D d.H z.2)

private theorem pathMultiplier_eq_centered (d : Row) (b : Bool) (z : LongList) (ω : Path.Point d.D) :
    pathMultiplier d b z ω = longCenteredTest d.D (Spine.test d b) z ω + testOffset d b z := by
  unfold pathMultiplier multiplier longCenteredTest testOffset
  ring

private theorem centeredTest_memLp (d : Row) (b : Bool) (z : LongList) :
    MemLp (longCenteredTest d.D (Spine.test d b) z) 2 (Path.law d.D) := by
  let _ := path_prob d.D
  have hM : Measurable (fun ω : Path.Point d.D => pathMultiplier d b z ω) :=
    (pathMultiplier_measurable d b z).mono (fun _ h => h.nullMeasurableSet) le_rfl
  obtain ⟨C, hC⟩ := multiplier_bound d b z
  have hf : MemLp (fun ω : Path.Point d.D => pathMultiplier d b z ω) 2 (Path.law d.D) :=
    MemLp.of_bound hM.aestronglyMeasurable C (.of_forall fun ω => by
      have h (p : Level) : ‖centeredSelf d.D p ω‖ ≤ 2 := by
        rw [Real.norm_eq_abs]
        exact (actualCenteredSelf_abs_le d.D p ω).trans (by norm_num)
      exact hC _ (h z.2) (h z.1))
  refine MemLp.ae_eq (.of_forall fun ω => ?_) (hf.sub (memLp_const (testOffset d b z)))
  change pathMultiplier d b z ω - testOffset d b z = _
  rw [pathMultiplier_eq_centered, add_sub_cancel_right]

private theorem integral_projection_pair (d : Row) (t : Level) {f g : Path.Point d.D → ℝ}
    (hf : MemLp f 2 (Path.law d.D)) (hg : MemLp g 2 (Path.law d.D)) :
    (∫ ω, f ω * (Path.law d.D)[g | Path.past d.D t] ω ∂Path.law d.D) =
      ∫ ω, (Path.law d.D)[f | Path.past d.D t] ω * g ω ∂Path.law d.D := by
  let _ := path_prob d.D
  let μ := Path.law d.D
  let m := Path.past d.D t
  let F := μ[f | m]
  let G := μ[g | m]
  have hm := Path.pastLe (D := d.D) (size_ge_two d) d.ht.1 t
  have hF : MemLp F 2 μ := hf.condExp (by norm_num)
  have hG : MemLp G 2 μ := hg.condExp (by norm_num)
  have hc (f₀ g₀ : Path.Point d.D → ℝ) (hm₀ : StronglyMeasurable[m] f₀)
      (hi : Integrable (f₀ * g₀) μ) (hj : Integrable g₀ μ) :
      (∫ ω, f₀ ω * g₀ ω ∂μ) = ∫ ω, f₀ ω * μ[g₀ | m] ω ∂μ :=
    (integral_condExp hm (f := f₀ * g₀)).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hm₀ hi hj))
  calc
    _ = ∫ ω, G ω * f ω ∂μ := integral_congr_ae (.of_forall fun _ => mul_comm _ _)
    _ = ∫ ω, G ω * F ω ∂μ := hc G f stronglyMeasurable_condExp (hG.integrable_mul hf) (hf.integrable (by norm_num))
    _ = ∫ ω, F ω * G ω ∂μ := integral_congr_ae (.of_forall fun _ => mul_comm _ _)
    _ = _ := (hc F g stronglyMeasurable_condExp (hF.integrable_mul hg) (hg.integrable (by norm_num))).symm

private def projectedResponse (d : Row) (b : Bool) (z : LongList) (j : Bool) (p : Level)
    (q : Option Level) : ℝ :=
  let f := longCenteredTest d.D (Spine.test d b) z
  let P := q.elim f (fun t => (Path.law d.D)[f | Path.past d.D t])
  ∫ ω, P ω * longFreshObservation d.D j p ω ∂Path.law d.D

private theorem projectedResponse_eq (d : Row) (b : Bool) (z : LongList) (j : Bool) (p : Level)
    (w : Spine.TimeChoice) :
    projectedResponse d b z j p (w.map (fun t => t z)) =
      Spine.response d (longProjection d.D (Spine.test d b) w) j z p := by
  cases w <;> rfl

private def residualAt (D : Trial) (p : Level) (q : Option Level) : Path.Point D → ℝ :=
  let X := longitudinalResidual D p
  q.elim X (fun t => (Path.law D)[X | Path.past D t])

private theorem overlapField_read (d : Row) (p : Level) (q : Option Level) (hq : ∀ t ∈ q, p ≤ t) :
    (fun ω : Path.Point d.D => overlapField d.D p q ω) =ᵐ[Path.law d.D]
      fun ω => centeredSelf d.D p ω + residualAt d.D p q ω := by
  cases q with
  | none =>
    exact .of_forall fun ω => by
      have h := centeredSelf_eq_inner d.D p ω
      change ⟪Path.x d.D p ω, Path.spin d.D ω⟫_ℝ - expectedSelfOverlap d.D p =
        centeredSelf d.D p ω + ⟪Path.x d.D p ω, Path.spin d.D ω - Path.x d.D p ω⟫_ℝ
      rw [h, inner_sub_right]
      ring
  | some t => exact parallelBranch_read (size_ge_two d) d.ht.1 (hq t rfl)

private theorem field_response (d : Row) (b : Bool) (z : LongList) (p : Level) (q : Option Level)
    (hq : ∀ t ∈ q, p ≤ t) :
    (∫ ω, pathMultiplier d b z ω * overlapField d.D p q ω ∂Path.law d.D) =
      projectedResponse d b z false p none + projectedResponse d b z true p q := by
  let _ := path_prob d.D
  let μ := Path.law d.D
  let G := longCenteredTest d.D (Spine.test d b) z
  let c := testOffset d b z
  let B := fun ω : Path.Point d.D => centeredSelf d.D p ω
  let Ξ := longitudinalResidual d.D p
  let R := residualAt d.D p q
  have hg : MemLp G 2 μ := centeredTest_memLp d b z
  have hb : MemLp B 2 μ := centeredSelf_memLp d.D p 2
  have hx : MemLp Ξ 2 μ := directionMemLp (size_ge_two d) d.ht.1 p p 2
  have hr : MemLp R 2 μ := by
    cases q with
    | none => exact hx
    | some t => exact hx.condExp (by norm_num)
  have hr0 : (∫ ω, R ω ∂μ) = 0 := by
    have h := longitudinalResidual_meanZero (D := d.D) (size_ge_two d) d.ht.1 p
    cases q with
    | none => exact h
    | some t => exact (integral_condExp (Path.pastLe (size_ge_two d) d.ht.1 t)).trans h
  have hC : (∫ ω, c * (B ω + R ω) ∂μ) = 0 := by
    rw [integral_const_mul, integral_add (hb.integrable (by norm_num)) (hr.integrable (by norm_num)),
      centeredSelf_mean_zero d p, hr0, add_zero, mul_zero]
  have hE : (∫ ω, G ω * R ω ∂μ) = projectedResponse d b z true p q := by
    cases q with
    | none => rfl
    | some t => exact integral_projection_pair d t hg hx
  calc
    _ = ∫ ω, G ω * (B ω + R ω) + c * (B ω + R ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [overlapField_read d p q hq] with ω hω
      rw [pathMultiplier_eq_centered, hω]
      exact add_mul _ _ _
    _ = (∫ ω, G ω * B ω ∂μ) + ∫ ω, G ω * R ω ∂μ := by
      have h₁ : Integrable (fun ω => G ω * (B ω + R ω)) μ := hg.integrable_mul (hb.add hr)
      have h₂ : Integrable (fun ω => c * (B ω + R ω)) μ := ((hb.add hr).integrable (by norm_num)).const_mul c
      rw [integral_add h₁ h₂, hC, add_zero]
      simp_rw [mul_add]
      exact integral_add (hg.integrable_mul hb) (hg.integrable_mul hr)
    _ = _ := congrArg (projectedResponse d b z false p none + ·) hE

private theorem projection_at_split_zero (d : Row) (b : Bool) (z : LongList) (p : Level) :
    projectedResponse d b z true p (some p) = 0 := by
  have h := integral_projection_pair d p (centeredTest_memLp d b z)
    (directionMemLp (D := d.D) (size_ge_two d) d.ht.1 p p 2)
  refine h.symm.trans ?_
  simpa only [Pi.zero_apply, mul_zero, integral_zero] using integral_congr_ae
    ((longitudinal_projection_zero (size_ge_two d) d.ht.1 p).mono fun ω hω =>
      congrArg (longCenteredTest d.D (Spine.test d b) z ω * ·) hω)

private theorem linear_projection (d : Row) (z : LongList) (p t : Level) (ht : z.2 ≤ t) :
    projectedResponse d false z true p (some t) = projectedResponse d false z true p none := by
  let f := longCenteredTest d.D (Spine.test d false) z
  let _ := path_prob d.D
  have hclip : Continuous (SKUpper.clip d.H) := by
    unfold SKUpper.clip
    fun_prop
  have hm : StronglyMeasurable[Path.past d.D z.2] f := by
    exact ((hclip.measurable.comp (centeredSelf_adapted (size_ge_two d) d.ht.1 z.2).measurable).sub_const _).stronglyMeasurable
  have h := condExp_of_stronglyMeasurable (Path.pastLe (size_ge_two d) d.ht.1 t)
    (hm.mono (Path.pastMono d.D ht)) ((centeredTest_memLp d false z).integrable (by norm_num))
  exact congrArg (fun g : Path.Point d.D → ℝ => ∫ ω, g ω * longitudinalResidual d.D p ω ∂Path.law d.D) h

private theorem split_assign (d : Row) (b : Bool) (h : ℝ) (r : Spine.Rte) (u : Spine.Slots r)
    (z : LongList) (y : Level) (hold : ¬Spine.old r) (hcurrent : Spine.split r ≠ Spine.stamp 1) :
    Spine.assign d b h r u z y (Spine.split r) = y := by
  simp [Spine.assign, show Spine.split r ≠ Spine.stamp 0 from hold, hcurrent]

private theorem departure_choice (d : Row) (b : Bool) (h : ℝ) (hh : h ∈ Icc (0 : ℝ) 1)
    {r : Spine.Rte} (hr : r ∈ routes 0 Spine.insertions Spine.initial) (hold : ¬Spine.old r)
    (hcurrent : Spine.split r ≠ Spine.stamp 1) (u : Spine.Slots r) (q : Option Level)
    (hq : ∀ t ∈ q, t ∈ r.tree.forkNodes) :
    ∃ (v : Spine.TimeChoice) (a : ℝ), Spine.permitted v ∧ (a = 0 ∨ a = 1) ∧
      ∀ z : LongList, z.2 ≤ z.1 → ∀ y : Level,
        projectedResponse d b z true y (q.map (Spine.assign d b h r u z y)) =
          a * projectedResponse d b z true y (v.map (fun t => t z)) := by
  cases q with
  | none => exact ⟨none, 1, .inl rfl, .inr rfl, fun _ _ _ => (one_mul _).symm⟩
  | some p =>
    by_cases hp0 : p = Spine.stamp 0
    · subst p
      refine ⟨some Prod.snd, 1, .inr (.inr (.inl rfl)), .inr rfl, fun z _ y => ?_⟩
      simp [Spine.assign]
    by_cases hp1 : p = Spine.stamp 1
    · subst p
      cases b
      · refine ⟨none, 1, .inl rfl, .inr rfl, fun z hz y => ?_⟩
        simpa [Spine.assign, hp0] using
          linear_projection d z y (Spine.clockAt d false h z) (clock_lower d z hz false h hh)
      · refine ⟨some Prod.fst, 1, .inr (.inl rfl), .inr rfl, fun z _ y => ?_⟩
        simp [Spine.assign, hp0, Spine.clockAt]
    by_cases hps : p = Spine.split r
    · subst p
      refine ⟨none, 0, .inl rfl, .inl rfl, fun z _ y => ?_⟩
      simpa only [Option.map_some, split_assign d b h r u z y hold hcurrent, zero_mul] using
        projection_at_split_zero d b z y
    have hp : p ∈ r.freeSlots := (route_clock_mem hr (hq p rfl)).resolve_right (not_or_intro hp0 hp1)
    have hm : p ∈ Spine.outerSlots r := by simp [Spine.outerSlots, hps, hp]
    refine ⟨some (fun _ => u ⟨p, hm⟩), 1, .inr (.inr (.inr ⟨u ⟨p, hm⟩, rfl⟩)), .inr rfl, ?_⟩
    intro z _ y
    simp [Spine.assign, hp0, hp1, hps, hm]

private theorem payoff_on_chart (d : Row) (b : Bool) (z : LongList) {r : Spine.Rte}
    (hr : r ∈ routes 0 Spine.insertions Spine.initial) (hlive : Spine.live r) (hold : ¬Spine.old r)
    (U : Spine.Tree) (j : Bool) (q : Option Level) (σ : Times) (p : Level)
    (hU : r.tree.trimKeep (fun x => x ∈ selected) = some U)
    (hChart : Rearranged U (chart j (Spine.split r) q)) (hTop : σ 1 = 1) (hp : σ (Spine.split r) = p)
    (ho : (r.tree.retimeClocks σ).forward 0) :
    Spine.prefixPayoff d b z (Spine.old r) (r.tree.retimeClocks σ) =
      projectedResponse d b z false p none + projectedResponse d b z true p (q.map σ) := by
  let T := r.tree.retimeClocks σ
  let V := U.retimeClocks σ
  let D := d.D
  let A := trialCompleted D d.ht.1
  let M := Spine.pairOnly
  let F := overlapTest D p
  let W := nativeMultiplier d b z
  have hV : T.trimKeep (fun x => x ∈ selected) = some V := by
    rw [CompactTree.retime_trim, hU, Option.map_some]
  have e : Rearranged V (chart j p (q.map σ)) := by
    simpa only [retime_chart, hp] using hChart.retime σ
  obtain ⟨hn, hl⟩ := route_labels hr
  have hnT : T.labels.Nodup := by simpa only [T, CompactTree.retime_labels] using hn
  have hnV : V.labels.Nodup := (e.labels.trans (chart_labels j p (q.map σ))).symm ▸ selected.nodup
  have hKeep : anchor ∈ selected := by simp
  have ha : anchor ∈ T.labels := by simpa only [T, CompactTree.retime_labels] using hl _ hKeep
  have haV : anchor ∈ V.labels := (trim_mem _ hV hKeep).mpr ha
  have hoV := CompactTree.trimKeep_forward _ 0 T ho hV
  have hoC := (rearranged_forward e 0).mp hoV
  have hq : ∀ t ∈ q.map σ, p ≤ t := by
    cases q with
    | none => simp
    | some q =>
      intro t ht
      cases ht
      exact hoC.2.1.1
  have hs : ¬T.shareLeaf (endpoint false) (endpoint true) := fun h =>
    hlive.1 ((CompactTree.retime_shareLeaf σ _ _ _).mp h)
  have hsplit : T.sharedLevel (endpoint false) (endpoint true) = p :=
    (CompactTree.retime_sharedLevel σ hTop _ _ _).trans hp
  have he : Spine.prefixPayoff d b z (Spine.old r) T = clippedAnchorNamed A D.profile.val D.s anchor T M F W := by
    simp only [Spine.prefixPayoff, ite_eq_right hold, markedFluctuation, hs, ite_false, atPair, hsplit]
    rfl
  calc
    _ = clippedAnchorNamed A D.profile.val D.s anchor T M F W := he
    _ = T.anchoredNamed A D.profile.val D.s anchor M F W := clippedAnchorNamed_eq _ _ _ _ _ ho _ _ _ hnT ha
    _ = V.anchoredNamed A D.profile.val D.s anchor M F W := by
      exact CompactTree.anchoredNamed_onTrim _ _ _ _ _ _ ho hnT ha M F W _ hKeep
        (fun _ hm => Finset.mem_insert_of_mem hm) hV
    _ = clippedAnchorNamed A D.profile.val D.s anchor V M F W :=
      (clippedAnchorNamed_eq _ _ _ _ _ hoV _ _ _ hnV haV).symm
    _ = clippedAnchorNamed A D.profile.val D.s anchor (chart j p (q.map σ)) M F W :=
      clippedAnchorNamed_stable _ _ _ _ e M F W
    _ = ∫ ω, pathMultiplier d b z ω * overlapField d.D p (q.map σ) ω ∂Path.law d.D :=
      chart_overlap d b z j p (q.map σ) hoC
    _ = _ := field_response d b z p (q.map σ) hq

private theorem response_congr (d : Row) (P Q : Spine.Version d) (z : LongList)
    (h : P z =ᵐ[Path.law d.D] Q z) (j : Bool) (p : Level) :
    Spine.response d P j z p = Spine.response d Q j z p :=
  integral_congr_ae (h.mono fun ω hω => congrArg (· * longFreshObservation d.D j p ω) hω)

public theorem SpineOnPath : SKSharp.Long.Spine.OnPathStatement := by
  intro _ _ d hd b h hh r hr hold hp s
  obtain ⟨hr, hlive⟩ := List.mem_filter.mp hr
  have hlive : Spine.live r := of_decide_eq_true hlive
  have hc := live_split_ne_current hlive
  have hs : Spine.split r ∈ r.tree.forkNodes := by
    obtain ⟨hn, hL⟩ := route_labels hr
    exact CompactTree.sharedLevel_mem hn (hL _ (by simp [Spine.pairOnly])) (hL _ (by simp [Spine.pairOnly])) hlive.1
  obtain ⟨U, j, q, hU, hChart, hq⟩ := prune_route hr hlive hp
  apply Eventually.of_forall
  intro u
  obtain ⟨v, a, hv, ha, hvq⟩ := departure_choice d b h hh hr hold hc u q hq
  refine ⟨none, v, a, .inl rfl, hv, ha, ?_⟩
  intro P Q hP hQ
  filter_upwards [(hd.bounds s).2.2.2.2.2, hP.2.2, hQ.2.2] with z hz hPz hQz
  apply Eventually.of_forall
  intro y
  let σ := Spine.assign d b h r u z y
  change Spine.weight d b h r u z y * Spine.prefixPayoff d b z (Spine.old r) (r.tree.retimeClocks σ) = _
  by_cases hAllow : r.allowed σ
  · rw [payoff_on_chart d b z hr hlive hold U j q σ y hU hChart (assign_top d b h hr u z y hs)
      (split_assign d b h r u z y hold hc) (assigned_forward d b h hh hr u z hz.2.1 y hAllow),
      hvq z hz.2.1 y, projectedResponse_eq d b z true y v,
      show projectedResponse d b z false y none = _ from projectedResponse_eq d b z false y none,
      response_congr d P _ z hPz false y, response_congr d Q _ z hQz true y]
  · have hw : Spine.weight d b h r u z y = 0 := by
      change Spine.scalar d b r σ = 0
      simp [Spine.scalar, Route.factor_eq, hAllow]
    simp [hw]

end

end SKSharp.Long.Proofs
