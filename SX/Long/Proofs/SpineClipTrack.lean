module
public import SX.Long.Statements.SpineThermal
import ShortMixedAnchorPriceRead
import ShortMixedAnchorForkRead
import PlacementRoutePrune
import ShortMixedSlotStamp
import ShortMixedForkThermal
import HeatChartFactor
import UQClipExterior

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.CompactShape Thermal UpperFlank Spine
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 800000

private theorem stamps_injective : Function.Injective stamp := by
  intro i j h
  have he : ((i.val : ℝ) + 1)/8 = ((j.val : ℝ) + 1)/8 := congrArg Subtype.val h
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

private theorem stamp_ne_zero (i : Fin 6) : stamp i ≠ 0 := by
  intro h
  have he : ((i.val : ℝ) + 1)/8 = 0 := congrArg Subtype.val h
  have hp : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  linarith

private theorem stamp_ne_one (i : Fin 6) : stamp i ≠ 1 := by
  intro h
  have he : ((i.val : ℝ) + 1)/8 = 1 := congrArg Subtype.val h
  have hp : (i.val : ℝ) < 6 := by exact_mod_cast i.isLt
  linarith

private abbrev aName : N := .inl left
private abbrev lName : N := .inl (some 0, false)
private abbrev rName : N := .inl (some 0, true)
private abbrev mName (e : Bool) : N := mark 0 e

private def oldTree (q t : Level) : Tree :=
  .fork q (.cons (.twig lName) (.cons (.twig rName)
    (.cons (.fork t (.cons (.twig aName) (.cons (.twig (.inl right)) .nil))) .nil)))

private theorem initial_eq : Spine.initial = oldTree (stamp 0) (stamp 1) := by
  rfl

private theorem base_labels (r : Rte) (hr : r ∈ routes 0 insertions Spine.initial) :
    r.tree.labels = [mark 0 false, mark 0 true, mark 1 false, mark 1 true,
      lName, rName, aName, .inl right] := by
  rw [route_names hr, initial_eq]
  rfl

private theorem base_nodup (r : Rte) (hr : r ∈ routes 0 insertions Spine.initial) :
    r.tree.labels.Nodup := by
  rw [base_labels r hr]
  decide

private theorem base_mem (r : Rte) (hr : r ∈ routes 0 insertions Spine.initial) :
    aName ∈ r.tree.labels ∧ lName ∈ r.tree.labels ∧ rName ∈ r.tree.labels ∧
      ∀ e, mName e ∈ r.tree.labels := by
  rw [base_labels r hr]
  refine ⟨by decide, by decide, by decide, fun e => ?_⟩
  cases e <;> decide

private theorem initial_unused : Unused (0 : Level) Spine.initial insertions := by
  refine ⟨by simp [insertions, stamps_injective.eq_iff], ?_⟩
  intro x hx
  simp only [insertions, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp [initial_eq, oldTree, CompactTree.forkNodes, CompactTree.forestForkNodes,
      CompactTree.twig, stamps_injective.eq_iff, stamp_ne_zero]

private theorem initial_clocks :
    (Spine.initial.windowForks univ).Nodup := by
  simp [initial_eq, oldTree, CompactTree.windowForks, CompactForest.windowForks,
    CompactTree.twig, stamps_injective.eq_iff]

private theorem fresh_split (r : Rte) (hr : r ∈ panels) (hro : ¬old r) :
    split r ∈ r.freeSlots := by
  have hr' := List.mem_filter.mp hr
  have hl : live r := of_decide_eq_true hr'.2
  have hn := base_nodup r hr'.1
  have hm := (base_mem r hr'.1).2.2.2
  have hp := (route_has_slot hr'.1 (split r)).mp
    (CompactTree.sharedLevel_mem hn (hm false) (hm true) hl.1)
  refine hp.resolve_right ?_
  intro hp
  have hp₁ : split r ≠ stamp 1 := by
    intro he
    have hh := hl.2
    simp [clockGateProduct, mixedSplitGates, clockGateFactor, hardClockGate, hl.1,
      show r.tree.sharedLevel (mark 0 false) (mark 0 true) = stamp 1 from he] at hh
  have hp₀ : split r ≠ stamp 0 := hro
  simp [initial_eq, oldTree, CompactTree.forkNodes, CompactTree.forestForkNodes,
    CompactTree.twig, hp₀, hp₁] at hp

private theorem free_stamp (r : Rte) (hr : r ∈ routes 0 insertions Spine.initial) {p : Level}
    (hp : p ∈ r.freeSlots) : p ≠ 0 ∧ p ≠ 1 ∧ p ≠ stamp 0 ∧ p ≠ stamp 1 := by
  have h := (freeSlots_sub hr).subset hp
  simp only [insertions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [stamp_ne_zero, stamp_ne_one, stamps_injective.eq_iff]

private theorem clean_assign (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (z : LongList) (hr : r ∈ routes 0 insertions Spine.initial) (hf : split r ∈ r.freeSlots)
    (y : Level) :
    assign d b h r u z y = Function.update (assign d b h r u z 0) (split r) y := by
  have he := free_stamp r hr hf
  funext p
  by_cases hp : p = split r
  · subst p
    simp [assign, he.2.2.1, he.2.2.2]
  · simp [assign, hp, Function.update_of_ne]

private theorem weight_allowed (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (z : LongList) (y : Level) (hw : weight d b h r u z y ≠ 0) :
    r.allowed (assign d b h r u z y) := by
  by_contra hn
  apply hw
  simp [Spine.weight, scalar, Route.factor_eq, hn]

private theorem zero_track (d : Row) (e : ℝ) (he : 0 ≤ e) (c f : Level → ℝ)
    (hf : ∀ᵐ y ∂freeMeasure d.D, f y = 0) : Track d e c f := by
  let hP : IsProbabilityMeasure (physicalLaw d.D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  refine ⟨Sample d.D, inferInstance, physicalLaw d.D, id, fun _ => 0, hP,
    MeasurePreserving.id _, measurable_const, ?_, ?_, ?_⟩
  · simp
  · simpa using sq_nonneg e
  filter_upwards [hf] with y hy
  simpa [hy, tau] using mul_nonneg (mul_nonneg (abs_nonneg (c y)) he) (Real.sqrt_nonneg (physicalThermalSquare d.D y))

private theorem centered_meas (d : Row) (p : Level) : Measurable (centeredSelf d.D p) := by
  have h : Measurable (fun x : Sample d.D => (p,x)) := measurable_const.prodMk measurable_id
  simpa only [Function.comp_def] using (actualCenteredSelf_joint d.D).comp h

private theorem clock_bound (d : Row) (b : Mode) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1)
    (z : LongList) (hz : Good d z) : z.2 ≤ clockAt d b h z := by
  cases b
  · have he := trialClockEquiv_strictMono d.D d.hc
    apply he.le_iff_le.mp
    simp only [clockAt, Bool.false_eq_true, ite_false, Homeomorph.apply_symm_apply]
    rw [show trialClockEquiv d.D d.hc z.2 = varianceMap d.D z.2 from
      congrFun (trialClockEquiv_eq d.D d.hc) z.2]
    have hq := (CompactRow.trialVarianceClock_properties d.D d.hc).2.1.monotone hz.2.1
    have hq' : (varianceMap d.D z.2 : ℝ) ≤ (varianceMap d.D z.1 : ℝ) := hq
    have h0 : 0 ≤ (1-h)*(varianceMap d.D z.2 : ℝ)+h*(varianceMap d.D z.1 : ℝ) := by
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hh.2) (varianceMap d.D z.2).property.1)
        (mul_nonneg hh.1 (varianceMap d.D z.1).property.1)
    have h1 : (1-h)*(varianceMap d.D z.2 : ℝ)+h*(varianceMap d.D z.1 : ℝ) ≤ 1 := by
      calc
        _ ≤ (1-h)*1+h*1 := add_le_add
          (mul_le_mul_of_nonneg_left (varianceMap d.D z.2).property.2 (sub_nonneg.mpr hh.2))
          (mul_le_mul_of_nonneg_left (varianceMap d.D z.1).property.2 hh.1)
        _ = 1 := by ring
    change (varianceMap d.D z.2 : ℝ) ≤ (Scalar.kernelLevel _ : ℝ)
    rw [show (Scalar.kernelLevel ((1-h)*(varianceMap d.D z.2 : ℝ)+h*(varianceMap d.D z.1 : ℝ)) : ℝ) =
        (1-h)*(varianceMap d.D z.2 : ℝ)+h*(varianceMap d.D z.1 : ℝ) by
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨h0,h1⟩)]
    nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hq')]
  · exact hz.2.1

mutual
private theorem forward_step (σ : Times) (x : N) (u a : Level) (T : Tree)
    {s : Step Tree} (hs : s ∈ steps x u a T) (hw : s.draw.Allows σ)
    (ho : (T.retimeClocks σ).forward (σ a)) : (s.result.retimeClocks σ).forward (σ a) := by
  cases T with
  | leaf A =>
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · trivial
    · exact ⟨hw.1.le, trivial, trivial, trivial⟩
  | fork v P =>
    simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with ⟨s,hs,rfl⟩ | rfl | rfl
    · exact ⟨ho.1, forward_forestStep σ x u v P hs hw ho.2⟩
    · exact ⟨ho.1, trivial, ho.2⟩
    · exact ⟨hw.1.le, ⟨hw.2.le, ho.2⟩, trivial, trivial⟩
termination_by structural T

private theorem forward_forestStep (σ : Times) (x : N) (u a : Level) (P : CompactForest N)
    {s : Step (CompactForest N)} (hs : s ∈ forestSteps x u a P) (hw : s.draw.Allows σ)
    (ho : (P.retimeClocks σ).forward (σ a)) : (s.result.retimeClocks σ).forward (σ a) := by
  cases P with
  | nil => simp [forestSteps] at hs
  | cons T P =>
    simp only [forestSteps, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩
    · exact ⟨forward_step σ x u a T hs hw ho.1, ho.2⟩
    · exact ⟨ho.1, forward_forestStep σ x u a P hs hw ho.2⟩
termination_by structural P
end

private theorem forward_route (σ : Times) (a : Level) (xs : List (N × Level))
    (T : Tree) (r : Rte) (hr : r ∈ routes a xs T) (hw : r.allowed σ)
    (ho : (T.retimeClocks σ).forward (σ a)) : (r.tree.retimeClocks σ).forward (σ a) := by
  induction xs generalizing T r with
  | nil =>
    simp only [routes,List.mem_singleton] at hr
    subst r
    exact ho
  | cons b xs ih =>
    obtain ⟨x,u⟩ := b
    rw [routes] at hr
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hr
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp h
    exact ih _ R hR (fun d hd => hw d (List.mem_cons_of_mem _ hd))
      (forward_step σ x u a T hs (hw _ (List.mem_cons_self ..)) ho)

private theorem old_clock_assign (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (z : LongList) (y : Level) :
    assign d b h r u z y (stamp 0) = z.2 ∧ assign d b h r u z y (stamp 1) = clockAt d b h z := by
  simp [assign, stamps_injective.eq_iff]

private theorem assign_terminal (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (z : LongList) (y : Level) (hr : r ∈ routes 0 insertions Spine.initial)
    (hf : split r ∈ r.freeSlots) (a : Level) (ha : a = 0 ∨ a = 1) :
    assign d b h r u z y a = a := by
  rcases ha with rfl | rfl
  · have he : 0 ∉ outerSlots r := fun h0 =>
      (free_stamp r hr (List.mem_toFinset.mp (Finset.mem_erase.mp h0).2)).1 rfl
    simp [assign, Ne.symm (stamp_ne_zero _), Ne.symm (free_stamp r hr hf).1, he]
  · have he : 1 ∉ outerSlots r := fun h1 =>
      (free_stamp r hr (List.mem_toFinset.mp (Finset.mem_erase.mp h1).2)).2.1 rfl
    simp [assign, Ne.symm (stamp_ne_one _), Ne.symm (free_stamp r hr hf).2.1, he]

private theorem assign_forward (d : Row) (b : Mode) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1)
    (r : Rte) (u : Slots r) (z : LongList) (hz : Good d z) (y : Level)
    (hr : r ∈ routes 0 insertions Spine.initial) (hfr : split r ∈ r.freeSlots)
    (hw : Spine.weight d b h r u z y ≠ 0) : (r.tree.retimeClocks (assign d b h r u z y)).forward 0 := by
  let σ := assign d b h r u z y
  have h0 : σ 0 = 0 := assign_terminal d b h r u z y hr hfr 0 (Or.inl rfl)
  rw [← h0]
  refine forward_route σ 0 insertions Spine.initial r hr (weight_allowed d b h r u z y hw) ?_
  rw [h0, initial_eq]
  obtain ⟨h₀,h₁⟩ := old_clock_assign d b h r u z y
  change 0 ≤ σ (stamp 0) ∧ True ∧ True ∧ ((σ (stamp 0) ≤ σ (stamp 1)) ∧ True ∧ True ∧ True) ∧ True
  change σ (stamp 0) = z.2 at h₀
  change σ (stamp 1) = clockAt d b h z at h₁
  rw [h₀,h₁]
  exact ⟨z.2.property.1,trivial,trivial,⟨clock_bound d b h hh z hz,trivial,trivial,trivial⟩,trivial⟩

private def oldNames : Finset N := {lName, rName, aName, .inl right}

private def keepOld (x : N) : Prop := x ∈ oldNames

private theorem no_mark_old (i : ℕ) (e : Bool) : mark i e ∉ oldNames := by simp [oldNames, mark]

private theorem trim_initial (r : Rte) (hr : r ∈ routes 0 insertions Spine.initial) :
    r.tree.trimKeep (keepOld) = some Spine.initial := by
  have h := route_prune (keep := keepOld) (R := r) (l := insertions) ?_ hr
  · rw [h,initial_eq]
    simp [oldTree, oldNames, keepOld, CompactTree.twig, CompactTree.trimKeep, CompactForest.trimKeep,
      left, right]
  · intro x hx
    simp only [insertions,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact no_mark_old _ _

private theorem window_mem {T : Tree} {x : Level} (h : x ∈ T.forkNodes) :
    x ∈ T.windowForks univ := (T.mem_windowForks univ _).mpr ⟨Set.mem_univ _,h⟩

private theorem window_forest_mem {P : CompactForest N} {x : Level}
    (h : x ∈ CompactTree.forestForkNodes P) :
    x ∈ P.windowForks univ := (P.mem_windowForks univ _).mpr ⟨Set.mem_univ _,h⟩

private theorem outside_unique (v : Level) (S : Heat.Spine N) (T : Tree)
    (hn : ((S.plug T).windowForks univ).Nodup) (hT : v ∈ T.forkNodes) : S.excludesClock v := by
  induction S with
  | hole => trivial
  | fork q L S R ih =>
    have hm := window_mem (CompactTree.plug_forkNodes S T hT)
    simp only [Heat.Spine.plug, CompactTree.windowForks, Set.mem_univ, ite_true,
      CompactForest.windowForks_append, CompactForest.windowForks, Multiset.nodup_cons,
      Multiset.mem_add, not_or, Multiset.nodup_add] at hn
    refine ⟨?_,?_,ih hn.2.2.1.1,?_⟩
    · exact fun e => hn.1.2.1 (e ▸ hm)
    · exact fun h => (Multiset.disjoint_left.mp hn.2.2.2) (window_forest_mem h) (Multiset.mem_add.mpr (Or.inl hm))
    · exact fun h => (Multiset.disjoint_left.mp hn.2.2.1.2.2) hm (window_forest_mem h)

private def outsideClocks : Heat.Spine N → Multiset Level
  | .hole => 0
  | .fork p L S R => p ::ₘ (L.windowForks univ + outsideClocks S + R.windowForks univ)

private theorem window_plug (S : Heat.Spine N) (T : Tree) :
    (S.plug T).windowForks univ = outsideClocks S + T.windowForks univ := by
  induction S with
  | hole => simp [outsideClocks, Heat.Spine.plug]
  | fork p L S R ih =>
    simp only [Heat.Spine.plug, CompactTree.windowForks, Set.mem_univ, ite_true,
      CompactForest.windowForks_append, CompactForest.windowForks, ih, outsideClocks, Multiset.cons_add]
    ac_rfl

private theorem trim_same_on_plug (k : N → Prop) (S : Heat.Spine N) (T U : Tree)
    (h : T.trimKeep k = U.trimKeep k) : (S.plug T).trimKeep k = (S.plug U).trimKeep k := by
  induction S with
  | hole => exact h
  | fork p L S R ih =>
    simp only [Heat.Spine.plug, Deletion.trim_fork, Heat.Spine.trim_append,
      CompactForest.trimKeep, ih]

private theorem has_child_to_keep (k : N → Prop) (P : CompactForest N) (hP : P ≠ .nil)
    (hlen : (P.trimKeep k).length ≤ 1) :
    ∃ (L : CompactForest N) (U : Tree) (R : CompactForest N),
      P = L.append (.cons U R) ∧ L.trimKeep k = .nil ∧ R.trimKeep k = .nil := by
  cases P with
  | nil => exact False.elim (hP rfl)
  | cons U R =>
    cases hU : U.trimKeep k with
    | some V =>
      refine ⟨.nil,U,R,rfl,rfl,?_⟩
      cases hR : R.trimKeep k with
      | nil => rfl
      | cons W Q =>
        simp only [CompactForest.trimKeep,hU,hR,CompactForest.length] at hlen
        omega
    | none =>
      cases R with
      | nil => exact ⟨.nil,U,.nil,rfl,rfl,rfl⟩
      | cons V R =>
        simp only [CompactForest.trimKeep,hU] at hlen
        obtain ⟨L,W,Q,e,hL,hQ⟩ := has_child_to_keep k (.cons V R) (by intro h; cases h) hlen
        exact ⟨.cons U L,W,Q,congrArg (CompactForest.cons U) e,
          by simp only [CompactForest.trimKeep,hU,hL],hQ⟩
termination_by structural P

private theorem old_side_absent (P : CompactForest N)
    (h : P.trimKeep (keepOld) = .nil) :
    ∀ x ∈ oldNames, x ∉ CompactTree.forestLabels P := by
  intro x hx hP
  have hh := CompactTree.trimKeepForest_empty_label_filter keepOld P h
  have hm : x ∈ (CompactTree.forestLabels P).filter (keepOld) :=
    Multiset.mem_filter.mpr ⟨hP,hx⟩
  rw [hh] at hm
  exact Multiset.notMem_zero _ hm

private theorem removed_branches (r : Rte) (hr : r ∈ routes 0 insertions Spine.initial)
    {v : Level} (hv₀ : v ≠ stamp 0) (hv₁ : v ≠ stamp 1)
    (S : Heat.Spine N) (P : CompactForest N)
    (hT : r.tree = S.plug (.fork v P)) (hP : P ≠ .nil) :
    ∃ (L : CompactForest N) (U : Tree) (R : CompactForest N),
      P = L.append (.cons U R) ∧
      (∀ x ∈ oldNames, x ∉ CompactTree.forestLabels L ∧ x ∉ CompactTree.forestLabels R) ∧
      (∀ t ∈ ({stamp 0,stamp 1} : Finset Level),
        t ∉ CompactTree.forestForkNodes L ∧ t ∉ CompactTree.forestForkNodes R) := by
  let keep := keepOld
  have hk := trim_initial r hr
  have hv : v ∉ Spine.initial.forkNodes := by
    simp [initial_eq, oldTree, CompactTree.forkNodes, CompactTree.forestForkNodes,
      CompactTree.twig, hv₀, hv₁]
  have hlen : (P.trimKeep keep).length ≤ 1 := by
    cases he : P.trimKeep keep with
    | nil => simp [CompactForest.length]
    | cons V Q =>
      cases Q with
      | nil => simp [CompactForest.length]
      | cons W Q =>
        have hf : (CompactTree.fork v P).trimKeep keep =
            some (.fork v (.cons V (.cons W Q))) := by
          simp only [CompactTree.trimKeep, he]
        have ht := S.trim_side_plug keep _ _ hf
        rw [← hT, hk] at ht
        have hN := CompactTree.plug_forkNodes (S.trimSide keep) (.fork v (.cons V (.cons W Q)))
          (show v ∈ (CompactTree.fork v (.cons V (.cons W Q))).forkNodes from Finset.mem_insert_self ..)
        exact (hv (Option.some.inj ht ▸ hN)).elim
  obtain ⟨L,U,R,hLR,hL,hR⟩ := has_child_to_keep keep P hP hlen
  refine ⟨L,U,R,hLR,fun x hx => ⟨old_side_absent L hL x hx, old_side_absent R hR x hx⟩,?_⟩
  have htrim : (CompactTree.fork v P).trimKeep keep = U.trimKeep keep := by
    rw [hLR, Deletion.trim_fork, Heat.Spine.trim_append, CompactForest.trimKeep, hL, hR]
    cases U.trimKeep keep <;> rfl
  have htrim' := trim_same_on_plug keep S _ _ htrim
  rw [← hT, hk] at htrim'
  have hset := CompactTree.trimKeep_forkNodes keep (S.plug U) _ htrim'.symm
  have hn := route_unique_clocks initial_unused hr initial_clocks
  rw [hT, window_plug, CompactTree.windowForks, ite_eq_left (Set.mem_univ _), hLR,
    CompactForest.windowForks_append, CompactForest.windowForks] at hn
  rw [Multiset.add_cons, Multiset.nodup_cons] at hn
  have hsum : (L.windowForks univ + R.windowForks univ +
      (outsideClocks S + U.windowForks univ)).Nodup := by
    convert hn.2 using 1
    ac_rfl
  intro t ht
  have ht' : t ∈ Spine.initial.forkNodes := by
    simpa [initial_eq, oldTree, CompactTree.forkNodes, CompactTree.forestForkNodes,
      CompactTree.twig] using ht
  have htu := window_mem (hset ht')
  rw [window_plug] at htu
  have hd := (Multiset.disjoint_left.mp (Multiset.nodup_add.mp hsum).2.2 · htu)
  exact ⟨fun h => hd (Multiset.mem_add.mpr (Or.inl (window_forest_mem h))),
    fun h => hd (Multiset.mem_add.mpr (Or.inr (window_forest_mem h)))⟩

private theorem trimSide_stem_subset (keep : N → Prop) (S : Heat.Spine N) :
    stem (S.trimSide keep) ⊆ stem S := by
  induction S with
  | hole => exact subset_rfl
  | fork q L S R ih =>
    rw [Heat.Spine.trimSide]
    split_ifs
    · exact ih.trans (subset_insert _ _)
    · intro t ht
      simp only [stem, Set.mem_insert_iff] at ht ⊢
      exact ht.imp_right (fun h => ih h)

private def initialStem : Heat.Spine N :=
  .fork (stamp 0) (.cons (.twig lName) (.cons (.twig rName) .nil))
    (.fork (stamp 1) .nil .hole (.cons (.twig (.inl right)) .nil)) .nil

private theorem anchor_trim (r : Rte) (hr : r ∈ routes 0 insertions Spine.initial)
    (S : Heat.Spine N) (A : Multiset N) (hT : r.tree = S.plug (.leaf A)) (ha : aName ∈ A) :
    S.trimSide (keepOld) = initialStem ∧ A.filter (keepOld) = {aName} := by
  have h := trim_initial r hr
  have hn := base_nodup r hr
  rw [hT] at h hn
  have hk : aName ∈ oldNames := by decide
  let keep := keepOld
  have hS := S.omitsOutside_of_plug_nodup (.leaf A) hn ha
  have hfocus := CompactTree.focus_trim keep aName hk S A ha hS _ h
  have hinit : Spine.initial.focus aName = some ⟨initialStem, {aName}⟩ := by
    simp [initial_eq, oldTree, initialStem, CompactTree.focus, CompactForest.focus,
      CompactTree.twig, left, right]
  rw [hinit] at hfocus
  have he := (Option.some.inj hfocus).symm
  exact ⟨congrArg LeafFocus.stem he, congrArg LeafFocus.terminal he⟩

private theorem anchor_stem (S : Heat.Spine N) (h : S.trimSide (keepOld) = initialStem) :
    stamp 0 ∈ stem S ∧ stamp 1 ∈ stem S := by
  have hsub := trimSide_stem_subset (keepOld) S
  rw [h] at hsub
  exact ⟨hsub (Set.mem_insert ..), hsub (Set.mem_insert_of_mem _ (Set.mem_insert ..))⟩

private abbrev Observation (n : ℕ) := AnisotropicObservationState n
private abbrev RawSample (n : ℕ) := AnisotropicDisorderBrownianSample n
private abbrev MarkedSample (n : ℕ) := RawSample n × Configuration n
private abbrev Record (n : ℕ) := (N → Configuration n) × (Level → Observation n)

private def emptyRecord (n : ℕ) : Record n :=
  (fun _ => default, fun _ => 0)

private def terminalRecord {n : ℕ} (s : Configuration n) : Record n :=
  (fun _ => s, fun _ => 0)

private def forkRecord {n : ℕ} (v : Level) (x : Observation n) (s : Record n) : Record n :=
  (s.1, Function.update s.2 v x)

private def mergeRecord {n : ℕ} (P : CompactForest N) (x y : Record n) : Record n :=
  (fun k => if k ∈ CompactTree.forestLabels P then x.1 k else y.1 k,
   fun t => if t ∈ CompactTree.forestForkNodes P then x.2 t else y.2 t)

private theorem terminalRecord_measurable {n : ℕ} : Measurable (@terminalRecord n) :=
  (Measurable.of_eval fun _ => measurable_id).prodMk measurable_const

private theorem forkRecord_measurable {n : ℕ} (v : Level) :
    Measurable (fun x : Observation n × Record n => forkRecord v x.1 x.2) := by
  apply measurable_snd.fst.prodMk
  apply Measurable.of_eval
  intro t
  by_cases ht : t = v
  · subst t
    simp only [Function.update_self]
    exact measurable_fst
  · simp only [Function.update_of_ne ht]
    exact (measurable_pi_apply t).comp measurable_snd.snd

private theorem mergeRecord_measurable {n : ℕ} (P : CompactForest N) :
    Measurable (fun z : Record n × Record n => mergeRecord P z.1 z.2) := by
  apply Measurable.prodMk <;> apply Measurable.of_eval
  · intro k
    by_cases h : k ∈ CompactTree.forestLabels P
    · simp only [ite_eq_left h]
      exact (measurable_pi_apply k).comp measurable_fst.fst
    · simp only [ite_eq_right h]
      exact (measurable_pi_apply k).comp measurable_snd.fst
  · intro t
    by_cases h : t ∈ CompactTree.forestForkNodes P
    · simp only [ite_eq_left h]
      exact (measurable_pi_apply t).comp measurable_fst.snd
    · simp only [ite_eq_right h]
      exact (measurable_pi_apply t).comp measurable_snd.snd

private theorem mergeRecord_append {n : ℕ} (L R : CompactForest N) (x y z : Record n) :
    mergeRecord (L.append R) (mergeRecord L x y) z = mergeRecord L x (mergeRecord R y z) := by
  apply Prod.ext
  · funext k
    simp only [mergeRecord, Heat.Spine.append_labels, Multiset.mem_add]
    split_ifs <;> simp_all
  · funext t
    simp only [mergeRecord, CompactForest.forkNodes_append, Finset.mem_union]
    split_ifs <;> simp_all

private def convolve {α : Type} [MeasurableSpace α] {n : ℕ} (P : CompactForest N)
    (L R : Kernel α (Record n)) : Kernel α (Record n) :=
  (L ×ₖ R).map (fun v => mergeRecord P v.1 v.2)

private instance {α : Type} [MeasurableSpace α] {n : ℕ} (P : CompactForest N)
    (L R : Kernel α (Record n)) [IsMarkovKernel L] [IsMarkovKernel R] :
    IsMarkovKernel (convolve P L R) := by
  exact Kernel.IsMarkovKernel.map _ (mergeRecord_measurable P)

private theorem convolve_lintegral {α : Type} [MeasurableSpace α] {n : ℕ} (P : CompactForest N)
    (L R : Kernel α (Record n)) [IsMarkovKernel L] [IsMarkovKernel R]
    (a : α) (f : Record n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v, f v ∂convolve P L R a) =
      lintegral (L a) (fun x => lintegral (R a) (fun y => f (mergeRecord P x y))) := by
  rw [convolve, Kernel.lintegral_map _ (mergeRecord_measurable P) _ hf]
  exact Kernel.lintegral_prod L R _ (hf.comp (mergeRecord_measurable P))

private theorem convolve_assoc {α : Type} [MeasurableSpace α] {n : ℕ} (L R : CompactForest N)
    (A B C : Kernel α (Record n)) [IsMarkovKernel A] [IsMarkovKernel B] [IsMarkovKernel C] :
    convolve (L.append R) (convolve L A B) C = convolve L A (convolve R B C) := by
  ext a U hU
  let f := U.indicator (fun _ : Record n => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hU
  rw [← lintegral_indicator_one hU, ← lintegral_indicator_one hU]
  change (∫⁻ v, f v ∂convolve (L.append R) (convolve L A B) C a) =
    ∫⁻ v, f v ∂convolve L A (convolve R B C) a
  rw [convolve_lintegral _ _ _ _ _ hf, convolve_lintegral _ _ _ _ _ hf,
      convolve_lintegral _ _ _ _ _]
  · congr 1
    funext x
    have hfx : Measurable (fun y : Record n => f (mergeRecord L x y)) :=
      hf.comp ((mergeRecord_measurable L).comp (measurable_const.prodMk measurable_id))
    rw [convolve_lintegral _ _ _ _ _ hfx]
    simp only [mergeRecord_append]
  · apply Measurable.lintegral_prod_right
    exact hf.comp (mergeRecord_measurable _)

private theorem convolve_nil {α : Type} [MeasurableSpace α] {n : ℕ}
    (K : Kernel α (Record n)) [IsMarkovKernel K] :
    convolve .nil (Kernel.const α (Measure.dirac (emptyRecord n))) K = K := by
  ext a U hU
  let f := U.indicator (1 : Record n → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hU
  rw [← lintegral_indicator_one hU, ← lintegral_indicator_one hU]
  change (∫⁻ x, f x ∂convolve _ _ K a) = ∫⁻ x, f x ∂K a
  rw [convolve_lintegral _ _ _ _ _ hf, Kernel.const_apply]
  change (∫⁻ _ : Record n, (∫⁻ y, f y ∂K a) ∂Measure.dirac (emptyRecord n)) = _
  simp

private def insertState {α : Type} [MeasurableSpace α] {n : ℕ} (v : Level)
    (X : α → Observation n) (hX : Measurable X) (K : Kernel α (Record n)) :
    Kernel α (Record n) :=
  (Kernel.deterministic X hX ×ₖ K).map (fun x => forkRecord v x.1 x.2)

private instance {α : Type} [MeasurableSpace α] {n : ℕ} (v : Level)
    (X : α → Observation n) (hX : Measurable X) (K : Kernel α (Record n)) [IsMarkovKernel K] :
    IsMarkovKernel (insertState v X hX K) := by
  exact Kernel.IsMarkovKernel.map _ (forkRecord_measurable v)

private theorem insertState_lintegral {α : Type} [MeasurableSpace α] {n : ℕ} (v : Level)
    (X : α → Observation n) (hX : Measurable X) (K : Kernel α (Record n)) [IsMarkovKernel K]
    (a : α) (f : Record n → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂insertState v X hX K a = ∫⁻ x, f (forkRecord v (X a) x) ∂K a := by
  rw [insertState, Kernel.lintegral_map _ (forkRecord_measurable v) _ hf]
  exact Kernel.lintegral_deterministic_prod hX K a (hf.comp (forkRecord_measurable v))

private theorem measurable_lintegral_at {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (K : Kernel α β) [IsSFiniteKernel K] (x : γ → α)
    (hx : Measurable x) {f : γ × β → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun a => ∫⁻ z, f (a,z) ∂K (x a)) :=
  hf.lintegral_kernel_prod_right' (κ := K.comap x hx)

private theorem convolve_three_lintegral {α : Type} [MeasurableSpace α] {n : ℕ}
    (L P : CompactForest N) (A B C : Kernel α (Record n))
    [IsMarkovKernel A] [IsMarkovKernel B] [IsMarkovKernel C]
    (a : α) (f : Record n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂convolve L A (convolve P B C) a) =
      ∫⁻ b, ∫⁻ l, ∫⁻ r, f (mergeRecord L l (mergeRecord P b r)) ∂(C a) ∂(A a) ∂(B a) := by
  rw [convolve_lintegral _ _ _ _ _ hf]
  have hm : Measurable
      (fun v : (Record n × Record n) × Record n =>
        f (mergeRecord L v.1.1 (mergeRecord P v.1.2 v.2))) :=
    hf.comp ((mergeRecord_measurable L).comp (measurable_fst.fst.prodMk
      ((mergeRecord_measurable P).comp (measurable_fst.snd.prodMk measurable_snd))))
  have he (l : Record n) :
      (∫⁻ y, f (mergeRecord L l y) ∂convolve P B C a) =
        ∫⁻ b, ∫⁻ r, f (mergeRecord L l (mergeRecord P b r)) ∂(C a) ∂(B a) :=
    convolve_lintegral _ _ _ _ _ (hf.comp ((mergeRecord_measurable L).comp
      (measurable_const.prodMk measurable_id)))
  simp_rw [he]
  exact lintegral_lintegral_swap hm.lintegral_prod_right'.aemeasurable

section Records

variable {n : ℕ} (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
variable (σ : Times)

mutual
private def recordKernel : Tree → Level → Kernel (Observation n) (Record n)
  | .leaf _, a =>
    (anisotropicObservationTerminalSpinKernel D μ a).map terminalRecord
  | .fork v P, a =>
    insertState v id measurable_id (forestRecordKernel P (σ v)) ∘ₖ
      anisotropicObservationTransition D μ a (σ v)

private def forestRecordKernel : CompactForest N → Level → Kernel (Observation n) (Record n)
  | .nil, _ => Kernel.const _ (Measure.dirac (emptyRecord n))
  | .cons T P, a => convolve (.cons T .nil) (recordKernel T a) (forestRecordKernel P a)

end

mutual
private theorem recordKernel_markov (T : Tree) (a : Level) :
    IsMarkovKernel (recordKernel D μ σ T a) := by
  cases T with
  | leaf A =>
    exact Kernel.IsMarkovKernel.map _ terminalRecord_measurable
  | fork v P =>
    have :=  forestRecordKernel_markov P (σ v)
    rw [recordKernel]
    infer_instance
termination_by structural T

private theorem forestRecordKernel_markov (P : CompactForest N) (a : Level) :
    IsMarkovKernel (forestRecordKernel D μ σ P a) := by
  cases P with
  | nil =>
    rw [forestRecordKernel]
    infer_instance
  | cons T P =>
    have :=  recordKernel_markov T a
    have :=  forestRecordKernel_markov P a
    rw [forestRecordKernel]
    infer_instance
termination_by structural P
end

attribute [local instance] recordKernel_markov forestRecordKernel_markov

private theorem forestRecordKernel_append (L R : CompactForest N) (a : Level) :
    forestRecordKernel D μ σ (L.append R) a =
      convolve L (forestRecordKernel D μ σ L a) (forestRecordKernel D μ σ R a) := by
  cases L with
  | nil => exact (convolve_nil _).symm
  | cons T L =>
    rw [CompactForest.append, forestRecordKernel, forestRecordKernel_append L R a, forestRecordKernel]
    exact (convolve_assoc (.cons T .nil) L _ _ _).symm
termination_by structural L

private abbrev native (a : Level) := anisotropicNativeObservation D μ a
private abbrev rawLaw (s : ℝ) := anisotropicMeasureSampleLaw D μ s
private abbrev markedLaw (s : ℝ) := anisotropicMeasureSpinPathLaw D μ s

private def followKernel (A : Multiset N) : Heat.Spine N → Kernel (MarkedSample n) (Record n)
  | .hole => Kernel.deterministic (terminalRecord ∘ Prod.snd) (terminalRecord_measurable.comp measurable_snd)
  | .fork v L S R =>
    let X := native D μ (σ v) ∘ Prod.fst
    let hX := (measurable_anisotropicNativeObservation D μ (σ v)).comp measurable_fst
    let KL := (forestRecordKernel D μ σ L (σ v)).comap X hX
    let KR := (forestRecordKernel D μ σ R (σ v)).comap X hX
    insertState v X hX (convolve L KL
      (convolve (.cons (S.plug (.leaf A)) .nil) (followKernel A S) KR))

private theorem followKernel_markov (A : Multiset N) (S : Heat.Spine N) :
    IsMarkovKernel (followKernel D μ σ A S) := by
  induction S with
  | hole =>
    rw [followKernel]
    infer_instance
  | fork v L S R ih =>
    have := ih
    rw [followKernel]
    infer_instance

attribute [local instance] followKernel_markov

private theorem markov_lintegral {Z : Type} [MeasurableSpace Z] (s : ℝ)
    (a b : Level) (hab : a ≤ b)
    (W : RawSample n → Z) (hW : Measurable[anisotropicBrownianFiltration n (a : ℝ).toNNReal] W)
    (F : Z × Observation n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, ∫⁻ x, F (W ω,x)
      ∂anisotropicObservationTransition D μ a b (native D μ a ω) ∂rawLaw D μ s) =
      ∫⁻ ω, F (W ω,native D μ b ω) ∂rawLaw D μ s := by
  let X := fun ω => (W ω, native D μ a ω)
  have hm := hW.mono ((anisotropicBrownianFiltration n).le _) le_rfl
  have hX : Measurable X := hm.prodMk (measurable_anisotropicNativeObservation D μ a)
  let G := F ∘ (fun z : (Z × Observation n) × Observation n => (z.1.1,z.2))
  have hG : Measurable G := hF.comp (measurable_fst.fst.prodMk measurable_snd)
  have h := anisotropic_native_full_past_transition_law D μ s a b hab W hW
  have hh := congrArg (fun P => ∫⁻ v, G v ∂P) h
  rw [Measure.lintegral_compProd hG, lintegral_map hG.lintegral_kernel_prod_right' hX,
    lintegral_map hG (hX.prodMk (measurable_anisotropicNativeObservation D μ b))] at hh
  exact hh.symm

private theorem terminal_lintegral {Z : Type} [MeasurableSpace Z] (s : ℝ)
    (a : Level) (W : RawSample n → Z)
    (hW : Measurable[anisotropicBrownianFiltration n (a : ℝ).toNNReal] W)
    (F : Z × Configuration n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, F (W ω.1,ω.2) ∂markedLaw D μ s) =
      ∫⁻ ω, ∫⁻ x, F (W ω,x) ∂anisotropicObservationTerminalSpinKernel D μ a
        (native D μ a ω) ∂rawLaw D μ s := by
  let K := (anisotropicTerminalSpinKernel D).comap
    (anisotropicObservationParameter D) (measurable_anisotropicObservationParameter D)
  let G (y : Z × Observation n) := ∫⁻ x, F (y.1,x) ∂K y.2
  have hG : Measurable G := Measurable.lintegral_kernel_prod_right'
    (κ := K.comap Prod.snd measurable_snd) (hF.comp (measurable_fst.fst.prodMk measurable_snd))
  have hm := hW.mono ((anisotropicBrownianFiltration n).le _) le_rfl
  unfold markedLaw anisotropicMeasureSpinPathLaw
  have hM : Measurable (fun ω : MarkedSample n => F (W ω.1,ω.2)) :=
    hF.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  rw [Measure.lintegral_compProd hM]
  calc
    _ = ∫⁻ ω, G (W ω, native D μ 1 ω) ∂rawLaw D μ s := by
      apply lintegral_congr
      intro ω
      dsimp only [G, K, native, anisotropicMeasureTerminalKernel, Kernel.comap_apply]
      rw [anisotropicObservationParameter_native]
    _ = ∫⁻ ω, ∫⁻ v, G (W ω,v)
        ∂anisotropicObservationTransition D μ a 1 (native D μ a ω) ∂rawLaw D μ s :=
      (markov_lintegral D μ s a 1 a.property.2 W hW G hG).symm
    _ = _ := by
      apply lintegral_congr
      intro ω
      exact (Kernel.lintegral_comp K _ _ (hF.comp (measurable_const.prodMk measurable_id))).symm

private theorem following_lintegral {Z : Type} [MeasurableSpace Z] (s : ℝ)
    (A : Multiset N) (S : Heat.Spine N) (a : Level) (hS : (S.retimeClocks σ).ordered a)
    (W : RawSample n → Z)
    (hW : Measurable[anisotropicBrownianFiltration n (a : ℝ).toNNReal] W)
    (F : Z × Record n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, ∫⁻ x, F (W ω.1,x) ∂followKernel D μ σ A S ω ∂markedLaw D μ s) =
      ∫⁻ ω, ∫⁻ x, F (W ω,x) ∂recordKernel D μ σ (S.plug (.leaf A)) a
        (native D μ a ω) ∂rawLaw D μ s := by
  induction S generalizing a Z with
  | hole =>
    simp only [followKernel, Heat.Spine.plug, recordKernel]
    let H := F ∘ (fun g : Z × Configuration n => (g.1, terminalRecord g.2))
    have hH : Measurable H := hF.comp (measurable_fst.prodMk (terminalRecord_measurable.comp measurable_snd))
    calc
      _ = ∫⁻ ω, H (W ω.1,ω.2) ∂markedLaw D μ s := by
        apply lintegral_congr
        intro ω
        have hm : Measurable (fun x : Record n => F (W ω.1,x)) :=
          hF.comp (measurable_const.prodMk measurable_id)
        rw [Kernel.deterministic_apply, lintegral_dirac' _ hm]
        rfl
      _ = _ := by
        rw [terminal_lintegral D μ s a W hW H hH]
        apply lintegral_congr
        intro ω
        exact (Kernel.lintegral_map _ terminalRecord_measurable _ (hF.comp
          (measurable_const.prodMk measurable_id))).symm
  | fork v L S R ih =>
    let q := σ v
    let P : CompactForest N := .cons (S.plug (.leaf A)) .nil
    let K := forestRecordKernel D μ σ L q
    let J := forestRecordKernel D μ σ R q
    let G (w : (Z × Observation n) × Record n) :=
      ∫⁻ l, ∫⁻ r, F (w.1.1, forkRecord v w.1.2
        (mergeRecord L l (mergeRecord P w.2 r))) ∂J w.1.2 ∂K w.1.2
    let g (u : (((Z × Observation n) × Record n) × Record n) × Record n) :=
      F (u.1.1.1.1, forkRecord v u.1.1.1.2 (mergeRecord L u.1.2 (mergeRecord P u.1.1.2 u.2)))
    have hg : Measurable g := by
      let E := (((Z × Observation n) × Record n) × Record n) × Record n
      have hm₀ : Measurable (fun u : E => mergeRecord P u.1.1.2 u.2) :=
        (mergeRecord_measurable P).comp (measurable_fst.fst.snd.prodMk measurable_snd)
      have hm₁ : Measurable (fun u : E => mergeRecord L u.1.2 (mergeRecord P u.1.1.2 u.2)) :=
        (mergeRecord_measurable L).comp (measurable_fst.snd.prodMk hm₀)
      have hm₂ : Measurable (fun u : E => forkRecord v u.1.1.1.2
          (mergeRecord L u.1.2 (mergeRecord P u.1.1.2 u.2))) :=
        (forkRecord_measurable v).comp (measurable_fst.fst.fst.snd.prodMk hm₁)
      exact hF.comp (measurable_fst.fst.fst.fst.prodMk hm₂)
    have hGL := measurable_lintegral_at J
      (fun u : ((Z × Observation n) × Record n) × Record n => u.1.1.2) measurable_fst.fst.snd hg
    have hG : Measurable G := measurable_lintegral_at K
      (fun u : (Z × Observation n) × Record n => u.1.2) measurable_fst.snd hGL
    have hw₁ : Measurable[anisotropicBrownianFiltration n (q : ℝ).toNNReal]
        (fun ω => (W ω, native D μ q ω)) :=
      (hW.mono ((anisotropicBrownianFiltration n).mono (Real.toNNReal_mono hS.1)) le_rfl).prodMk
        (adapted_anisotropicNativeObservation D μ q)
    have h₁ := ih q hS.2 (fun ω => (W ω, native D μ q ω)) hw₁ G hG
    let H (w : Z × Observation n) :=
      ∫⁻ x, G (w,x) ∂recordKernel D μ σ (S.plug (.leaf A)) q w.2
    have hH : Measurable H := hG.lintegral_kernel_prod_right'
      (κ := (recordKernel D μ σ (S.plug (.leaf A)) q).comap Prod.snd measurable_snd)
    calc
      _ = ∫⁻ ω, ∫⁻ x, G ((W ω.1,native D μ q ω.1),x)
          ∂followKernel D μ σ A S ω ∂markedLaw D μ s := by
        apply lintegral_congr
        intro ω
        have hf : Measurable (fun x : Record n => F (W ω.1,x)) :=
          hF.comp (measurable_const.prodMk measurable_id)
        rw [followKernel, insertState_lintegral _ _ _ _ _ _ hf]
        have hg : Measurable (fun x : Record n => F (W ω.1,forkRecord v (native D μ q ω.1) x)) :=
          hf.comp ((forkRecord_measurable v).comp (measurable_const.prodMk measurable_id))
        simp only [Function.comp_apply]
        rw [convolve_three_lintegral _ _ _ _ _ _ _ hg]
        rfl
      _ = _ := by
        rw [h₁, ← markov_lintegral D μ s a q hS.1 W hW H hH]
        apply lintegral_congr
        intro ω
        have hf : Measurable (fun x : Record n => F (W ω,x)) :=
          hF.comp (measurable_const.prodMk measurable_id)
        rw [Heat.Spine.plug, recordKernel, Kernel.lintegral_comp _ _ _ hf]
        apply lintegral_congr
        intro v'
        have hg : Measurable (fun x : Record n => F (W ω,forkRecord v v' x)) :=
          hf.comp ((forkRecord_measurable v).comp (measurable_const.prodMk measurable_id))
        rw [forestRecordKernel_append, forestRecordKernel, insertState_lintegral _ _ _ _ _ _ hf]
        simp only [id_eq]
        rw [convolve_three_lintegral _ _ _ _ _ _ _ hg]

end Records

attribute [local instance] recordKernel_markov forestRecordKernel_markov followKernel_markov

private def spinProduct {n : ℕ} (A : Multiset N) (f : N → Configuration n → ℝ)
    (r : Record n) : ℝ := (A.map (fun x => f x (r.1 x))).prod

private theorem spinProduct_meas {n : ℕ} (A : Multiset N) (f : N → Configuration n → ℝ) :
    Measurable (spinProduct A f) := by
  induction A using Multiset.induction_on with
  | empty => exact measurable_const
  | cons x A ih =>
    have hm : Measurable (fun v : Record n => f x (v.1 x)) :=
      (measurable_of_finite (f x)).comp ((measurable_pi_apply x).comp measurable_fst)
    have he : spinProduct (x ::ₘ A) f = fun v => f x (v.1 x) * spinProduct A f v := by
      funext v
      simp only [spinProduct, Multiset.map_cons, Multiset.prod_cons]
    rw [he]
    exact hm.fun_mul ih

private theorem spinProduct_bound {n : ℕ} (A : Multiset N) {f : N → Configuration n → ℝ}
    (hf : ∀ x s, ‖f x s‖ ≤ 1) (r : Record n) : ‖spinProduct A f r‖ ≤ 1 := by
  induction A using Multiset.induction_on with
  | empty => simp [spinProduct]
  | cons x A ih =>
    simp only [spinProduct, Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact (mul_le_mul (hf _ _) ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem bounded_integrable {α : Type} [MeasurableSpace α] (P : Measure α)
    [IsFiniteMeasure P] {F : α → ℝ} (hm : Measurable F) {C : ℝ} (hF : ∀ a, ‖F a‖ ≤ C) :
    Integrable F P := Integrable.of_bound hm.aestronglyMeasurable C (.of_forall hF)

private theorem convolve_spinProduct {α : Type} [MeasurableSpace α] {n : ℕ}
    (P : CompactForest N) (B : Multiset N)
    (A C : Kernel α (Record n)) [IsMarkovKernel A] [IsMarkovKernel C]
    (a : α) (f : N → Configuration n → ℝ)
    (h : Disjoint (CompactTree.forestLabels P) B) :
    (∫ r, spinProduct (CompactTree.forestLabels P + B) f r ∂convolve P A C a) =
      (∫ r, spinProduct (CompactTree.forestLabels P) f r ∂A a) *
      ∫ r, spinProduct B f r ∂C a := by
  rw [convolve, Kernel.map_apply _ (mergeRecord_measurable P),
    integral_map (mergeRecord_measurable P).aemeasurable (spinProduct_meas _ _).aestronglyMeasurable,
    Kernel.prod_apply, ← integral_prod_mul]
  apply integral_congr_ae
  refine .of_forall fun r => ?_
  simp only [spinProduct, Multiset.map_add, Multiset.prod_add]
  congr 1
  · congr 1
    exact Multiset.map_congr rfl (fun x hx => by simp [mergeRecord,hx])
  · congr 1
    exact Multiset.map_congr rfl (fun x hx => by
      have hn : x ∉ CompactTree.forestLabels P := fun hx' => Multiset.disjoint_left.mp h hx' hx
      simp [mergeRecord, hn])

private theorem insertState_integral_spinProduct {α : Type} [MeasurableSpace α] {n : ℕ}
    (v : Level) (X : α → Observation n) (hX : Measurable X)
    (K : Kernel α (Record n)) [IsMarkovKernel K]
    (a : α) (A : Multiset N) (f : N → Configuration n → ℝ) :
    (∫ r, spinProduct A f r ∂insertState v X hX K a) = ∫ r, spinProduct A f r ∂K a := by
  rw [insertState, Kernel.map_apply _ (forkRecord_measurable v),
    integral_map (forkRecord_measurable v).aemeasurable (spinProduct_meas _ _).aestronglyMeasurable]
  change (∫ x, spinProduct A f x.2 ∂(Kernel.deterministic X hX ×ₖ K) a) = _
  rw [Kernel.prod_apply]
  rw [integral_fun_snd, probReal_univ, one_smul]

section Products
variable {n : ℕ} (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
  (σ : Times) (f : N → Configuration n → ℝ)

mutual
private theorem recordKernel_product (hf : ∀ x s, ‖f x s‖ ≤ 1) (T : Tree) (a : Level) (hn : T.labels.Nodup)
    (v : Observation n) :
    (∫ r, spinProduct T.labels f r ∂recordKernel D μ σ T a v) =
      conditionalTensor D μ f a (T.retimeClocks σ) v := by
  cases T with
  | leaf A =>
    rw [recordKernel, Kernel.map_apply _ terminalRecord_measurable,
      integral_map terminalRecord_measurable.aemeasurable (spinProduct_meas _ _).aestronglyMeasurable]
    rfl
  | fork q P =>
    rw [recordKernel, Kernel.integral_comp (bounded_integrable _ (spinProduct_meas _ _)
      (spinProduct_bound _ hf))]
    change _ = ∫ w, conditionalForestTensor D μ f (σ q) (P.retimeClocks σ) w
      ∂anisotropicObservationTransition D μ a (σ q) v
    apply integral_congr_ae
    exact .of_forall fun w => (insertState_integral_spinProduct q id measurable_id _ _ _ _).trans
      (forestRecordKernel_product hf P (σ q) hn w)
termination_by structural T

private theorem forestRecordKernel_product (hf : ∀ x s, ‖f x s‖ ≤ 1) (P : CompactForest N) (a : Level)
    (hn : (CompactTree.forestLabels P).Nodup) (v : Observation n) :
    (∫ r, spinProduct (CompactTree.forestLabels P) f r ∂forestRecordKernel D μ σ P a v) =
      conditionalForestTensor D μ f a (P.retimeClocks σ) v := by
  cases P with
  | nil => simp [forestRecordKernel, spinProduct, CompactTree.forestLabels,
    CompactForest.retimeClocks, conditionalForestTensor]
  | cons T P =>
    obtain ⟨hT,hP,hd⟩ := Multiset.nodup_add.mp hn
    rw [forestRecordKernel]
    have hT₀ : CompactTree.forestLabels (.cons T .nil) = T.labels := by simp [CompactTree.forestLabels]
    change (∫ r, spinProduct (T.labels + CompactTree.forestLabels P) f r
        ∂convolve (.cons T .nil) (recordKernel D μ σ T a) (forestRecordKernel D μ σ P a) v) = _
    rw [← hT₀, convolve_spinProduct _ _ _ _ _ _ (hT₀ ▸ hd), hT₀,
      recordKernel_product hf T a hT v, forestRecordKernel_product hf P a hP v]
    rfl
termination_by structural P
end

private theorem followKernel_product (hf : ∀ x s, ‖f x s‖ ≤ 1) (A : Multiset N) (S : Heat.Spine N)
    (hn : (S.plug (.leaf A)).labels.Nodup) (w : MarkedSample n) :
    (∫ r, spinProduct (S.plug (.leaf A)).labels f r ∂followKernel D μ σ A S w) =
      (A.map (fun x => f x w.2)).prod * (S.retimeClocks σ).nativeWeight D μ f w.1 := by
  induction S with
  | hole =>
    rw [followKernel, Kernel.deterministic_apply, integral_dirac' _ _ (spinProduct_meas _ _).stronglyMeasurable]
    simp [Heat.Spine.plug, Heat.Spine.retimeClocks, Heat.Spine.nativeWeight, spinProduct, terminalRecord, CompactTree.labels]
  | fork q L S R ih =>
    let T := S.plug (.leaf A)
    have hlabels :
        (Heat.Spine.fork q L S R |>.plug (.leaf A)).labels =
          CompactTree.forestLabels L + (T.labels + CompactTree.forestLabels R) := by
      change CompactTree.forestLabels (L.append (.cons T R)) = _
      rw [Heat.Spine.append_labels]
      rfl
    rw [hlabels] at hn ⊢
    obtain ⟨hL,hTR,hdis⟩ := Multiset.nodup_add.mp hn
    obtain ⟨hT,hR,hdis'⟩ := Multiset.nodup_add.mp hTR
    have hT₀ : CompactTree.forestLabels (.cons T .nil) = T.labels := by simp [CompactTree.forestLabels]
    rw [followKernel, insertState_integral_spinProduct, convolve_spinProduct _ _ _ _ _ _ hdis]
    have hprod := convolve_spinProduct (.cons T .nil) (CompactTree.forestLabels R)
      (followKernel D μ σ A S)
      ((forestRecordKernel D μ σ R (σ q)).comap (native D μ (σ q) ∘ Prod.fst)
        ((measurable_anisotropicNativeObservation D μ (σ q)).comp measurable_fst))
      w f (hT₀ ▸ hdis')
    rw [hT₀] at hprod
    rw [hprod]
    simp only [Kernel.comap_apply, Function.comp_apply]
    rw [forestRecordKernel_product D μ σ f hf L _ hL, forestRecordKernel_product D μ σ f hf R _ hR,
      ih hT]
    simp only [Heat.Spine.retimeClocks, Heat.Spine.nativeWeight]
    ring
end Products

private def readRecord {n : ℕ} (M : Finset N) (r : Record n) : Assignment (Configuration n) M :=
  fun x => r.1 x

private theorem observe_measurable {n : ℕ} (M : Finset N) : Measurable (@readRecord n M) :=
  Measurable.of_eval fun x => (measurable_pi_apply x.val).comp measurable_fst

private theorem spinProduct_indicator {n : ℕ} (A : Multiset N) (M : Finset N)
    (hM : ∀ x ∈ M, x ∈ A) (a : Assignment (Configuration n) M) (r : Record n) :
    spinProduct A (indicatorObs (fun _ _ => 1) M a) r =
      if readRecord M r = a then 1 else 0 := by
  by_cases he : readRecord M r = a
  · rw [ite_eq_left he]
    have hh (x : N) : indicatorObs (fun _ _ => 1) M a x (r.1 x) = 1 := by
      by_cases hx : x ∈ M
      · have hr : r.1 x = a ⟨x,hx⟩ := congrFun he ⟨x,hx⟩
        simp [indicatorObs, hx, Cascade.stateIndicator, hr]
      · simp [indicatorObs, hx]
    simp [spinProduct, hh]
  · rw [ite_eq_right he, spinProduct]
    have hh : ∃ x : M, r.1 x ≠ a x := by
      by_contra! h
      exact he (funext h)
    obtain ⟨x,hx⟩ := hh
    apply Multiset.prod_eq_zero
    exact Multiset.mem_map.mpr ⟨x, hM _ x.property, by
      simp [indicatorObs, x.property, Cascade.stateIndicator, hx]⟩

private def recordedLaw {n : ℕ} (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (σ : Times) (A : Multiset N) (S : Heat.Spine N) :
    Measure (MarkedSample n × Record n) :=
  markedLaw D μ s ⊗ₘ followKernel D μ σ A S

private instance {n : ℕ} (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (σ : Times) (A : Multiset N) (S : Heat.Spine N) :
    IsProbabilityMeasure (recordedLaw D μ s σ A S) := by
  unfold recordedLaw
  infer_instance

private theorem recordedLaw_fst {n : ℕ} (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (σ : Times) (A : Multiset N) (S : Heat.Spine N) :
    MeasurePreserving Prod.fst (recordedLaw D μ s σ A S) (markedLaw D μ s) :=
  ⟨measurable_fst, Measure.fst_compProd _ _⟩

private theorem record_marginal {n : ℕ} (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (σ : Times) (A : Multiset N) (S : Heat.Spine N) (hS : (S.retimeClocks σ).ordered 0) :
    (recordedLaw D μ s σ A S).map Prod.snd =
      recordKernel D μ σ (S.plug (.leaf A)) 0 ∘ₘ anisotropicObservationInitialLaw D μ s := by
  ext E hE
  let f := E.indicator (fun _ : Record n => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hE
  rw [Measure.map_apply measurable_snd hE, ← lintegral_indicator_one (hE.preimage measurable_snd),
    ← lintegral_indicator_one hE]
  change (∫⁻ v, f v.2 ∂recordedLaw D μ s σ A S) = _
  have hf' : Measurable (fun v : MarkedSample n × Record n => f v.2) := hf.comp measurable_snd
  rw [recordedLaw, Measure.lintegral_compProd hf']
  have h := following_lintegral D μ σ s A S 0 hS (fun _ => ())
    measurable_const (fun v : Unit × Record n => f v.2) (hf.comp measurable_snd)
  change (∫⁻ ω, ∫⁻ r, f r ∂followKernel D μ σ A S ω ∂markedLaw D μ s) = _ at h
  rw [h]
  have hb := Measure.lintegral_bind
    (m := anisotropicObservationInitialLaw D μ s)
    (recordKernel D μ σ (S.plug (.leaf A)) 0).aemeasurable hf.aemeasurable
  change _ = (∫⁻ v, f v ∂recordKernel D μ σ (S.plug (.leaf A)) 0 ∘ₘ
    anisotropicObservationInitialLaw D μ s)
  rw [hb]
  have h0 := anisotropicNativeObservation_initial_law D μ s
  rw [← h0, lintegral_map hf.lintegral_kernel (measurable_anisotropicNativeObservation D μ 0)]

private theorem follow_assignments (d : Row) (σ : Times) (A : Multiset N) (S : Heat.Spine N)
    (M : Finset N) (hM : ∀ x ∈ M, x ∈ (S.plug (.leaf A)).labels)
    (hn : (S.plug (.leaf A)).labels.Nodup) (w : MarkedSample d.D.N) :
    (followKernel (trialCompleted d.D d.ht.1) d.D.profile.val σ A S w).map (readRecord M) =
      (((S.retimeClocks σ).sideKernel (trialCompleted d.D d.ht.1) d.D.profile.val) w.1).map
        (fun v => readNames M ((S.retimeClocks σ).sideSpinShape A)
          ((S.retimeClocks σ).readSideSpin A (w,v))) := by
  let D := trialCompleted d.D d.ht.1
  let μ := d.D.profile.val
  let S' := S.retimeClocks σ
  let K := followKernel D μ σ A S w
  let J := S'.sideKernel D μ w.1
  let spin (v : Heat.Spine.SideOutcome d.D.N S') := readNames M (S'.sideSpinShape A) (S'.readSideSpin A (w,v))
  let _ := forestOutcomeSingleton (S := Configuration d.D.N) S'.sideShape
  have hJ := S'.sideKernel_markov D μ
  change K.map (readRecord M) = J.map spin
  apply Measure.ext_of_singleton
  intro a
  let f := indicatorObs (fun _ _ => 1) M a
  have ha : Measurable (fun z : Assignment (Configuration d.D.N) M => if z = a then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_singleton a) measurable_const
  have he (P : Measure (Assignment (Configuration d.D.N) M)) :
      (∫ z, (if z = a then (1 : ℝ) else 0) ∂P) = P.real {a} := by
    have he' : (fun z : Assignment (Configuration d.D.N) M => if z = a then (1 : ℝ) else 0) =
        ({a} : Set (Assignment (Configuration d.D.N) M)).indicator (fun _ => 1) := by
      funext x
      simp [Set.indicator]
    rw [he', integral_indicator (measurableSet_singleton a)]
    simp [Measure.real]
  have imp : ∀ (P Q : Measure (Assignment (Configuration d.D.N) M)), [IsFiniteMeasure P] →
      [IsFiniteMeasure Q] → P.real {a} = Q.real {a} → P {a} = Q {a} := by
    intro P Q _ _ hh
    exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top Q _) |>.mp hh
  have hspin : Measurable spin := measurable_of_finite _
  have hK : IsProbabilityMeasure K := inferInstance
  have hJ' : IsProbabilityMeasure J := inferInstance
  apply imp
  rw [← he, ← he,
    integral_map (observe_measurable M).aemeasurable ha.aestronglyMeasurable,
    integral_map hspin.aemeasurable ha.aestronglyMeasurable]
  have hlabels : shapeLabels (S'.sideSpinShape A) = (S.plug (.leaf A)).labels := by
    rw [S'.sideSpinShape_labels]
    rw [show S'.plug (.leaf A) = (S.plug (.leaf A)).retimeClocks σ from (Heat.Spine.retime_plug σ S (.leaf A)).symm]
    rw [CompactTree.retime_labels]
  let _ : DecidableEq N := Classical.decEq _
  have hc : ∀ x ∈ M, (shapeLabels (S'.sideSpinShape A)).count x = 1 := by
    simpa only [hlabels] using fun x hx => Multiset.count_eq_one_of_mem hn (hM x hx)
  simp_rw [← spinProduct_indicator _ M hM a]
  rw [followKernel_product D μ σ f (indicatorObs_norm_one M a) A S hn]
  have hpoint (v : Heat.Spine.SideOutcome d.D.N S') :
      (if spin v = a then (1 : ℝ) else 0) =
        (A.map (fun x => f x w.2)).prod * forestTensor f S'.sideShape v := by
    have ht := indicator_tensor M a (S'.sideSpinShape A) (S'.readSideSpin A (w,v))
    rw [(agrees_readNames M a _ _ hc)] at ht
    change forestTensor f S'.sideShape v * ((A.map fun x => f x w.2).prod * 1) = _ at ht
    rw [mul_one, mul_comm] at ht
    by_cases he : a = spin v
    · have he' : a = readNames M (S'.sideSpinShape A) (S'.readSideSpin A (w,v)) := he
      rw [ite_eq_left he'] at ht
      rw [ite_eq_left he.symm]
      exact ht.symm
    · have he' : a ≠ readNames M (S'.sideSpinShape A) (S'.readSideSpin A (w,v)) := he
      rw [ite_eq_right he'] at ht
      rw [ite_eq_right (Ne.symm he)]
      exact ht.symm
  calc
    _ = (A.map (fun x => f x w.2)).prod *
        ∫ v, forestTensor f S'.sideShape v ∂J := by rw [S'.sideKernel_tensor D μ f]
    _ = _ := by rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun v => (hpoint v).symm)

private def SafeAt (v : Level) (M : Finset N) (J : Finset Level) : Heat.Spine N → Prop
  | .hole => True
  | .fork p L S R =>
    v ∉ CompactTree.forestForkNodes L ∧ v ∉ CompactTree.forestForkNodes R ∧ SafeAt v M J S ∧
    (p = v → (∀ x ∈ M, x ∉ CompactTree.forestLabels L ∧ x ∉ CompactTree.forestLabels R) ∧
      ∀ t ∈ J, t ≠ v ∧ t ∉ CompactTree.forestForkNodes L ∧ t ∉ CompactTree.forestForkNodes R)

private theorem safe_of_excludes {v : Level} {M : Finset N} {J : Finset Level}
    (S : Heat.Spine N) (h : S.excludesClock v) : SafeAt v M J S := by
  induction S with
  | hole => trivial
  | fork p L S R ih =>
    exact ⟨h.2.1,h.2.2.2,ih h.2.2.1,fun hp => (h.1 hp.symm).elim⟩

private theorem safe_attach {v : Level} {M : Finset N} {J : Finset Level}
    (S T : Heat.Spine N) (hs : S.excludesClock v) (ht : SafeAt v M J T) :
    SafeAt v M J (S.attach T) := by
  induction S with
  | hole => exact ht
  | fork p L S R ih =>
    exact ⟨hs.2.1,hs.2.2.2,ih hs.2.2.1,fun hp => (hs.1 hp.symm).elim⟩

section Freeze
variable {n : ℕ} (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)

mutual
private theorem recordKernel_congr (σ σ' : Times) (T : Tree) (a : Level)
    (h : ∀ t ∈ T.forkNodes, σ t = σ' t) :
    recordKernel D μ σ T a = recordKernel D μ σ' T a := by
  cases T with
  | leaf A => rfl
  | fork p P =>
    have hp := h p (Finset.mem_insert_self ..)
    rw [recordKernel, recordKernel, hp, forestRecordKernel_congr σ σ' P _ (fun t ht =>
      h t (Finset.mem_insert_of_mem ht))]
termination_by structural T

private theorem forestRecordKernel_congr (σ σ' : Times) (P : CompactForest N) (a : Level)
    (h : ∀ t ∈ CompactTree.forestForkNodes P, σ t = σ' t) :
    forestRecordKernel D μ σ P a = forestRecordKernel D μ σ' P a := by
  cases P with
  | nil => rfl
  | cons T P =>
    rw [forestRecordKernel, forestRecordKernel,
      recordKernel_congr σ σ' T _ (fun t ht => h t (Finset.mem_union_left _ ht)),
      forestRecordKernel_congr σ σ' P _ (fun t ht => h t (Finset.mem_union_right _ ht))]
termination_by structural P
end

private def readAt {n : ℕ} {E : Type} (T : Tree) (M : Finset N) (J : Finset Level)
    (F : Record n → E) : Prop :=
  ∀ r r', (∀ x ∈ M, x ∈ T.labels → r.1 x = r'.1 x) →
    (∀ t ∈ J, t ∈ T.forkNodes → r.2 t = r'.2 t) → F r = F r'

private theorem packing_meas {n : ℕ} (p : Level) (L P : CompactForest N) (v : Observation n) :
    Measurable (fun w : (Record n × Record n) × Record n =>
      forkRecord p v (mergeRecord L w.1.2 (mergeRecord P w.1.1 w.2))) := by
  have h₀ : Measurable (fun w : (Record n × Record n) × Record n => mergeRecord P w.1.1 w.2) :=
    (mergeRecord_measurable P).comp (measurable_fst.fst.prodMk measurable_snd)
  have h₁ : Measurable (fun w : (Record n × Record n) × Record n =>
      mergeRecord L w.1.2 (mergeRecord P w.1.1 w.2)) :=
    (mergeRecord_measurable L).comp (measurable_fst.snd.prodMk h₀)
  exact (forkRecord_measurable p).comp (measurable_const.prodMk h₁)

private theorem follow_freeze (σ σ' : Times) {v : Level}
    (hσ : ∀ p, p ≠ v → σ p = σ' p) (M : Finset N) (J : Finset Level) (A : Multiset N)
    (S : Heat.Spine N) (hS : SafeAt v M J S) (w : MarkedSample n)
    (F : Record n → ℝ≥0∞) (hF : Measurable F) (dep : readAt (S.plug (.leaf A)) M J F) :
    (∫⁻ r, F r ∂followKernel D μ σ A S w) = ∫⁻ r, F r ∂followKernel D μ σ' A S w := by
  induction S generalizing F with
  | hole => rfl
  | fork p L S R ih =>
    let T := S.plug (.leaf A)
    let P : CompactForest N := .cons T .nil
    let pack (x : Observation n) (c l r : Record n) :=
      forkRecord p x (mergeRecord L l (mergeRecord P c r))
    have hmeas x : Measurable (fun u : (Record n × Record n) × Record n =>
        F (pack x u.1.1 u.1.2 u.2)) := hF.comp (packing_meas p L P x)
    have expand (a : Times) :
        (∫⁻ r, F r ∂followKernel D μ a A (.fork p L S R) w) =
          ∫⁻ c, ∫⁻ l, ∫⁻ r, F (pack (native D μ (a p) w.1) c l r)
            ∂(forestRecordKernel D μ a R (a p) (native D μ (a p) w.1))
            ∂(forestRecordKernel D μ a L (a p) (native D μ (a p) w.1))
            ∂(followKernel D μ a A S w) := by
      rw [followKernel, insertState_lintegral _ _ _ _ _ _ hF]
      simp only [Function.comp_apply]
      exact convolve_three_lintegral _ _ _ _ _ _ _ (hF.comp ((forkRecord_measurable p).comp
        (measurable_const.prodMk measurable_id)))
    rw [expand σ, expand σ']
    have hlabels : (Heat.Spine.fork p L S R |>.plug (.leaf A)).labels =
        CompactTree.forestLabels L + (T.labels + CompactTree.forestLabels R) := by
      change CompactTree.forestLabels (L.append (.cons T R)) = _
      rw [Heat.Spine.append_labels]
      rfl
    have hclocks : (Heat.Spine.fork p L S R |>.plug (.leaf A)).forkNodes =
        insert p (CompactTree.forestForkNodes L ∪ (T.forkNodes ∪ CompactTree.forestForkNodes R)) := by
      simp [Heat.Spine.plug, CompactTree.forkNodes, CompactForest.forkNodes_append,
        CompactTree.forestForkNodes, T]
    by_cases hp : p = v
    · have off := hS.2.2.2 hp
      have hpack (x : Observation n) (c l r : Record n) : F (pack x c l r) = F c := by
        apply dep
        · intro a ha hA
          have hn := off.1 a ha
          have ht : a ∈ T.labels := by
            simpa only [hlabels, Multiset.mem_add, hn.1, hn.2, false_or, or_false] using hA
          simp [pack, forkRecord, mergeRecord, hn.1, P, CompactTree.forestLabels, ht]
        · intro t ht hT
          obtain ⟨htv, hL, hR⟩ := off.2 t ht
          have htp : t ≠ p := hp ▸ htv
          have hs' : t ∈ T.forkNodes := by
            simpa only [hclocks, Finset.mem_insert, Finset.mem_union, htp,hL,hR,false_or,or_false] using hT
          simp [pack, forkRecord, mergeRecord, Function.update_of_ne htp,hL,P,
            CompactTree.forestForkNodes,hs']
      simp only [hpack, lintegral_const, measure_univ, mul_one]
      apply ih hS.2.2.1 F hF
      intro x x' hx ht
      apply (hpack (native D μ (σ p) w.1) x (emptyRecord n) (emptyRecord n)).symm.trans
      apply Eq.trans _ (hpack (native D μ (σ p) w.1) x' (emptyRecord n) (emptyRecord n))
      apply dep
      · intro a ha hA
        have hn := off.1 a ha
        have hm : a ∈ T.labels := by
          simpa only [hlabels, Multiset.mem_add, hn.1,hn.2,false_or,or_false] using hA
        simp [pack, forkRecord, mergeRecord, hn.1, P, CompactTree.forestLabels, hm, hx a ha hm]
      · intro t ht' hT
        obtain ⟨htv,hL,hR⟩ := off.2 t ht'
        have htp : t ≠ p := hp ▸ htv
        have hm : t ∈ T.forkNodes := by
          simpa only [hclocks, Finset.mem_insert, Finset.mem_union, htp,hL,hR,false_or,or_false] using hT
        simp [pack, forkRecord, mergeRecord, Function.update_of_ne htp,hL,P,
          CompactTree.forestForkNodes,hm,ht t ht' hm]
    · have hL := forestRecordKernel_congr D μ σ σ' L (σ' p)
        (fun t ht => hσ t (fun e => hS.1 (e ▸ ht)))
      have hR := forestRecordKernel_congr D μ σ σ' R (σ' p)
        (fun t ht => hσ t (fun e => hS.2.1 (e ▸ ht)))
      rw [hσ p hp, hL, hR]
      apply ih hS.2.2.1
      · exact (hmeas _).lintegral_prod_right'.lintegral_prod_right'
      · intro c c' hc hc'
        apply lintegral_congr
        intro l
        apply lintegral_congr
        intro r
        apply dep
        · intro x hx _
          by_cases ht : x ∈ T.labels
          · simp [pack, forkRecord, mergeRecord, P, CompactTree.forestLabels, ht, hc x hx ht]
          · simp [pack, forkRecord, mergeRecord, P, CompactTree.forestLabels, ht]
        · intro t ht _
          by_cases hl : t ∈ T.forkNodes
          · simp [pack, forkRecord, mergeRecord, P, CompactTree.forestForkNodes, hl, hc' t ht hl,
              Function.update_apply]
          · simp [pack, forkRecord, mergeRecord, P, CompactTree.forestForkNodes, hl, Function.update_apply]

private theorem follow_state (σ : Times) (A : Multiset N) (S : Heat.Spine N)
    (hn : ((S.plug (.leaf A)).windowForks univ).Nodup) (w : MarkedSample n)
    (t : Level) (ht : t ∈ stem S) :
    ∀ᵐ r ∂followKernel D μ σ A S w, r.2 t = native D μ (σ t) w.1 := by
  let F (r : Record n) : ℝ≥0∞ := if r.2 t = native D μ (σ t) w.1 then 0 else 1
  have hF : Measurable F :=
    measurable_const.ite (measurableSet_eq_fun ((measurable_pi_apply t).comp measurable_snd) measurable_const)
      measurable_const
  suffices he : ∫⁻ r, F r ∂followKernel D μ σ A S w = 0 by
    filter_upwards [(lintegral_eq_zero_iff hF).mp he] with r hr
    by_contra h
    simp [F,h] at hr
  induction S with
  | hole => exact ht.elim
  | fork p L S R ih =>
    have hE (x : Record n) : Measurable (fun r => F (forkRecord p (native D μ (σ p) w.1) r)) :=
      hF.comp ((forkRecord_measurable p).comp (measurable_const.prodMk measurable_id))
    rw [followKernel, insertState_lintegral _ _ _ _ _ _ hF]
    simp only [Function.comp_apply]
    rw [convolve_three_lintegral _ _ _ _ _ _ _ (hE (emptyRecord n))]
    by_cases hp : p = t
    · subst p
      simp [F, forkRecord]
    · have ht' : t ∈ stem S := (Set.mem_insert_iff.mp ht).resolve_left (Ne.symm hp)
      have hm := stem_slot S (.leaf A) ht'
      have hw := window_mem hm
      simp only [Heat.Spine.plug, CompactTree.windowForks, Set.mem_univ, ite_true,
        CompactForest.windowForks_append, CompactForest.windowForks, Multiset.nodup_cons,
        Multiset.nodup_add] at hn
      have hL : t ∉ CompactTree.forestForkNodes L :=
        fun he => (Multiset.disjoint_left.mp hn.2.2.2) (window_forest_mem he)
          (Multiset.mem_add.mpr (Or.inl hw))
      simp only [F, forkRecord, Function.update_of_ne (Ne.symm hp), mergeRecord, hL, ite_false,
        CompactTree.forestForkNodes, Finset.union_empty, hm, ite_true, lintegral_const, measure_univ, mul_one]
      exact ih hn.2.2.1.1 ht'

end Freeze

private theorem loss_nonneg (d : Row) (hd : Data d) (b : Mode) (z : LongList) :
    0 ≤ loss d b z := by
  unfold loss
  have hH := hd.pos.1.le
  have hB := hH.trans hd.pos.2.1
  have hτ (y : Level) : 0 ≤ tau d y := Real.sqrt_nonneg _
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact mul_nonneg (by norm_num) (hτ z.2)
  · simp only [ite_true]
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hB (hτ z.2))
      (mul_nonneg hH (add_nonneg (hτ z.1) (Real.sqrt_nonneg _))))

private def clipPredictor (d : Row) (b : Mode) (z : LongList) (x w : ℝ) : ℝ :=
  test d b z x w - (if b then 0 else clipMeanAt d.D d.H z.2)

private theorem clipPredictor_measurable (d : Row) (b : Mode) (z : LongList) :
    Measurable (fun x : ℝ × ℝ => clipPredictor d b z x.1 x.2) := by
  cases b <;> simp only [clipPredictor, Spine.test, Bool.false_eq_true, ite_false, ite_true] <;>
    unfold SKUpper.clip <;> fun_prop

private theorem clipPredictor_bound (d : Row) (hd : Data d) (b : Mode) (z : LongList) :
    ∃ C : ℝ, ∀ x w : ℝ, ‖x‖ ≤ 2 → ‖w‖ ≤ 2 → ‖clipPredictor d b z x w‖ ≤ C := by
  refine ⟨d.H * (4 + d.B) + 2 * |clipMeanAt d.D d.H z.2| + d.H + |clipMeanAt d.D d.H z.2|, ?_⟩
  intro x w hx hw
  have hH := hd.pos.1.le
  have hB := hH.trans hd.pos.2.1
  rw [Real.norm_eq_abs] at hx hw
  have h₁ := clip_abs_bound (x := x) hH
  have ht : 0 ≤ d.H * (4 + d.B) := mul_nonneg hH (by linarith)
  cases b
  · simp only [clipPredictor, Spine.test, Bool.false_eq_true, ite_false, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by nlinarith [abs_nonneg (clipMeanAt d.D d.H z.2)])
  · have h₂ := clip_abs_bound (x := w) (show 0 ≤ 2 * |x| + d.B by positivity)
    have h₃ : |SKUpper.clip (2 * |x| + d.B) w| ≤ 4 + d.B := h₂.trans (by linarith)
    simp only [clipPredictor, Spine.test, ite_true, sub_zero, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₄ := mul_le_mul h₁ h₃ (abs_nonneg _) hH
    have h₅ := mul_le_mul_of_nonneg_left hw (abs_nonneg (clipMeanAt d.D d.H z.2))
    linarith [abs_nonneg (clipMeanAt d.D d.H z.2)]

private def nativeShift (d : Row) (b : Mode) (z : LongList)
    (x w : Observation d.D.N) (s : Path.PairSpin d.D) : ℝ :=
  centeredPairClipAt d.D d.H z.2 s.1 s.2 *
    (if b then nativeForkPredictor d.D d.ht.1 z.1 w else 1) -
  clipPredictor d b z (nativeForkPredictor d.D d.ht.1 z.2 x) (nativeForkPredictor d.D d.ht.1 z.1 w)

private theorem nativeShift_measurable (d : Row) (b : Mode) (z : LongList) :
    Measurable (fun v : (Observation d.D.N × Observation d.D.N) × Path.PairSpin d.D =>
      nativeShift d b z v.1.1 v.1.2 v.2) := by
  have hx : Measurable (nativeForkPredictor d.D d.ht.1 z.2) := nativePairRead_measurable _ _ _ _
  have hw : Measurable (nativeForkPredictor d.D d.ht.1 z.1) := nativePairRead_measurable _ _ _ _
  have hs : Measurable (fun s : Path.PairSpin d.D => centeredPairClipAt d.D d.H z.2 s.1 s.2) :=
    measurable_of_finite _
  exact ((hs.comp measurable_snd).mul (by cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
                                         <;> first | exact measurable_const | exact hw.comp measurable_fst.snd)).sub
    ((clipPredictor_measurable d b z).comp ((hx.comp measurable_fst.fst).prodMk
      (hw.comp measurable_fst.snd)))

private def oldSpins {n : ℕ} (w : N → Configuration n) : Configuration n × Configuration n :=
  (w lName, w rName)

private def offSpins {n : ℕ} (w : N → Configuration n) : Configuration n × Configuration n :=
  (w (mName false), w (mName true))

private theorem old_mem_kept : lName ∈ kept ∧ rName ∈ kept := by decide
private theorem mark_mem_kept (e : Bool) : mName e ∈ kept := by cases e <;> decide
private theorem mark_mem_pair (e : Bool) : mName e ∈ pairOnly := by cases e <;> decide

private theorem marked_read (d : Row) (T : Tree) (y : Level)
    (hs : ¬T.shareLeaf (mName false) (mName true))
    (hy : T.sharedLevel (mName false) (mName true) = y) (w : N → Configuration d.D.N) :
    markedFluctuation d.D 0 T w = centeredDrawOverlap d.D y (offSpins w) := by
  simp only [markedFluctuation, mName] at hs hy ⊢
  rw [ite_eq_right hs, hy]
  rfl

private theorem prefixPayoff_read (d : Row) (hd : Data d) (b : Mode) (z : LongList) (y : Level)
    (S : Heat.Spine N) (A : Multiset N) (ha : aName ∈ A)
    (hn : (S.plug (.leaf A)).labels.Nodup)
    (ho : (S.plug (.leaf A)).forward 0)
    (hm : ∀ e, mName e ∈ (S.plug (.leaf A)).labels)
    (hs : ¬(S.plug (.leaf A)).shareLeaf (mName false) (mName true))
    (hy : (S.plug (.leaf A)).sharedLevel (mName false) (mName true) = y) :
    prefixPayoff d b z False (S.plug (.leaf A)) =
      ∫ v, clipPredictor d b z (anchorPredictor d.D d.ht.1 z.2 v.1.1)
        (anchorPredictor d.D d.ht.1 z.1 v.1.1) *
        centeredDrawOverlap d.D y (offSpins (anchoredSpins d.D S A v))
        ∂anchoredLaw d.D d.ht.1 S := by
  let T := S.plug (.leaf A)
  let W := fun ω => clipPredictor d b z (anchorPredictor d.D d.ht.1 z.2 ω)
    (anchorPredictor d.D d.ht.1 z.1 ω)
  have hW : Measurable W := (clipPredictor_measurable d b z).comp
    ((anchorPredictor_measurable _ _ _).prodMk (anchorPredictor_measurable _ _ _))
  obtain ⟨C, hC⟩ := clipPredictor_bound d hd b z
  have hWb : ∀ ω, ‖W ω‖ ≤ C := fun ω => hC _ _
    (anchorPredictor_bound _ _ _ _) (anchorPredictor_bound _ _ _ _)
  have hA : aName ∈ T.labels := S.mem_plug (.leaf A) ha
  have hS := S.omitsOutside_of_plug_nodup (.leaf A) hn ha
  let _ : DecidableEq N := Classical.decEq _
  have hcount : ∀ a ∈ pairOnly, T.labels.count a = 1 := by
    intro a ha'
    apply Multiset.count_eq_one_of_mem hn
    simp only [pairOnly, Finset.mem_insert, Finset.mem_singleton] at ha'
    rcases ha' with rfl | rfl
    · exact hm false
    · exact hm true
  simp only [prefixPayoff, ↓reduceIte]
  change clippedAnchorNamed (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s aName T pairOnly
    (fun a => markedFluctuation d.D 0 T (readAssignment a)) W = _
  rw [clippedAnchorNamed_eq _ _ _ _ T ho _ _ _ hn hA, CompactTree.anchoredNamed,
    show T.focus aName = some ⟨S,A⟩ from S.focus_plug _ _ ha hS, Option.elim_some,
    S.anchoredNamed_sideLaw _ _ _ A pairOnly _ W hW hWb hcount]
  apply integral_congr_ae (.of_forall fun v => ?_)
  rw [marked_read d T y hs hy]
  have hread (e : Bool) : readAssignment (readNames pairOnly (S.sideSpinShape A) (S.readSideSpin A v))
      (mName e) = anchoredSpins d.D S A v (mName e) := read_mem _ (mark_mem_pair e)
  unfold offSpins
  rw [hread false, hread true]

private theorem predict_read (d : Row) (b : Mode) (z : LongList) (y : Level)
    (S : Heat.Spine N) (A : Multiset N) (ha : aName ∈ A)
    (hn : (S.plug (.leaf A)).labels.Nodup) (ho : (S.plug (.leaf A)).forward 0)
    (hm : ∀ x ∈ kept, x ∈ (S.plug (.leaf A)).labels)
    (hs : ¬(S.plug (.leaf A)).shareLeaf (mName false) (mName true))
    (hy : (S.plug (.leaf A)).sharedLevel (mName false) (mName true) = y) :
    predict d b z (S.plug (.leaf A)) =
      ∫ v, (centeredPairClipAt d.D d.H z.2 (anchoredSpins d.D S A v lName)
        (anchoredSpins d.D S A v rName) * (if b then anchorPredictor d.D d.ht.1 z.1 v.1.1 else 1)) *
        centeredDrawOverlap d.D y (offSpins (anchoredSpins d.D S A v))
        ∂anchoredLaw d.D d.ht.1 S := by
  let T := S.plug (.leaf A)
  cases b
  · simp only [predict, Bool.false_eq_true, ite_false, raw, mul_one]
    rw [Rearranged.restore_ordered _ _ _ ho,
      T.retime_eq_of_fixed id (fun _ _ => rfl), productMoment,
      namedEval_anchored _ _ _ ((S.clockOrdered_plug 0 (.leaf A)).mp ho).1 A hn]
    apply integral_congr_ae (.of_forall fun v => ?_)
    rw [Finset.prod_singleton, marked_read d T y hs hy]
    rfl
  · have hG : ∀ f g : O → Configuration d.D.N,
        (∀ x ∈ ({(some 0,false), (some 0,true)} : Finset O), f x = g x) →
        (args d.D d.H z).2 f = (args d.D d.H z).2 g := by
      intro f g h
      unfold args
      dsimp only
      rw [h _ (by simp), h _ (by simp)]
    have hR : ∀ x ∈ ({(some 0,false), (some 0,true)} : Finset O), Sum.inl x ∈ kept := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact old_mem_kept.1
      · exact old_mem_kept.2
    simp only [predict, ite_true]
    rw [mixedProjectedMoment_anchored _ _ _ _ _ _ _ _ _ ha ho hn _ hG hR hm
      (mark_mem_kept false) (mark_mem_kept true)]
    apply integral_congr_ae (.of_forall fun v => ?_)
    rw [marked_read d T y hs hy]
    change _ * (centeredPairClipAt d.D d.H z.2 _ _ * _) = _
    ring

private def spinIndicator {n : ℕ} (s t : Configuration n) : ℝ := if t = s then 1 else 0

private def pairTest {n : ℕ} (x y : N) (s : Configuration n × Configuration n)
    (k : N) (t : Configuration n) : ℝ :=
  if k = x then spinIndicator s.1 t else if k = y then spinIndicator s.2 t else 1

private theorem pairTest_bound {n : ℕ} (x y : N) (s : Configuration n × Configuration n) :
    ∀ k t, ‖pairTest x y s k t‖ ≤ 1 := by
  intro k t
  unfold pairTest spinIndicator
  split_ifs <;> norm_num

private theorem pairTest_product {n : ℕ} {A : Multiset N} (hn : A.Nodup)
    {x y : N} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (s : Configuration n × Configuration n) (w : Record n) :
    spinProduct A (pairTest x y s) w = spinIndicator s.1 (w.1 x) * spinIndicator s.2 (w.1 y) := by
  obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem hx
  have hB := Multiset.nodup_cons.mp hn
  have hyB := (Multiset.mem_cons.mp hy).resolve_left hxy.symm
  obtain ⟨C,rfl⟩ := Multiset.exists_cons_of_mem hyB
  have hC := Multiset.nodup_cons.mp hB.2
  have hxC : x ∉ C := fun h => hB.1 (Multiset.mem_cons_of_mem h)
  have he : (C.map (fun z => pairTest x y s z (w.1 z))).prod = 1 := by
    have he' := Multiset.map_congr (rfl : C = C)
      (fun z hz => show pairTest x y s z (w.1 z) = (1 : ℝ) by
        have hzx : z ≠ x := fun h => hxC (h ▸ hz)
        have hzy : z ≠ y := fun h => hC.1 (h ▸ hz)
        rw [pairTest,ite_eq_right hzx,ite_eq_right hzy])
    rw [he']
    simp
  rw [spinProduct, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,he,mul_one]
  simp [pairTest, Ne.symm hxy]

private theorem pair_marginal {n : ℕ} (P : Measure (Record n)) [IsProbabilityMeasure P]
    (Q : Measure (Configuration n)) [IsProbabilityMeasure Q]
    (A : Multiset N) (hn : A.Nodup) (x y : N) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (h : ∀ s : Configuration n × Configuration n,
      (∫ r, spinProduct A (pairTest x y s) r ∂P) =
        (∫ a, spinIndicator s.1 a ∂Q) * ∫ a, spinIndicator s.2 a ∂Q) :
    P.map (fun r => (r.1 x,r.1 y)) = Q.prod Q := by
  have hm : Measurable (fun r : Record n => (r.1 x,r.1 y)) :=
    ((measurable_pi_apply x).comp measurable_fst).prodMk ((measurable_pi_apply y).comp measurable_fst)
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure P)
  apply Measure.ext_of_singleton
  intro s
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let test := ({s} : Set (Configuration n × Configuration n)).indicator (fun _ => (1 : ℝ))
  have ht : Measurable test := measurable_const.indicator (measurableSet_singleton s)
  change (P.map (fun r => (r.1 x,r.1 y))).real {s} = (Q.prod Q).real {s}
  have he (R : Measure (Configuration n × Configuration n)) :
      (integral R test) = R.real {s} := by
    rw [integral_indicator (measurableSet_singleton s)]
    simp [Measure.real]
  rw [← he, ← he, integral_map hm.aemeasurable ht.aestronglyMeasurable]
  have hpt (q : Configuration n × Configuration n) :
      test q = spinIndicator s.1 q.1 * spinIndicator s.2 q.2 := by
    simp only [test, Set.indicator, Set.mem_singleton_iff, Prod.ext_iff, spinIndicator]
    split_ifs <;> simp_all
  calc
    _ = ∫ r, spinProduct A (pairTest x y s) r ∂P := by
      apply integral_congr_ae
      exact .of_forall fun r => (hpt (r.1 x,r.1 y)).trans (pairTest_product hn hx hy hxy s r).symm
    _ = (∫ a, spinIndicator s.1 a ∂Q) * ∫ a, spinIndicator s.2 a ∂Q := h s
    _ = _ := by
      rw [← integral_prod_mul]
      apply integral_congr_ae
      exact .of_forall fun r => (hpt r).symm

private theorem original_pair_marginal (d : Row) (σ : Times) (z : LongList)
    (S : Heat.Spine N) (A : Multiset N)
    (hn : (S.plug (.leaf A)).labels.Nodup) (hS : (S.retimeClocks σ).sideOrdered)
    (ha : lName ∈ (S.plug (.leaf A)).labels) (hb : rName ∈ (S.plug (.leaf A)).labels)
    (hT : S.trimSide (keepOld) = initialStem)
    (hA : A.filter (keepOld) = {aName})
    (hq : σ (stamp 0) = z.2) (w : MarkedSample d.D.N) :
    (followKernel (trialCompleted d.D d.ht.1) d.D.profile.val σ A S w).map
      (fun r => oldSpins r.1) =
      (nativeTerminal d.D d.ht.1 z.2 ×ₖ nativeTerminal d.D d.ht.1 z.2)
        (native (trialCompleted d.D d.ht.1) d.D.profile.val z.2 w.1) := by
  let D := trialCompleted d.D d.ht.1
  let μ := d.D.profile.val
  let K := nativeTerminal d.D d.ht.1 z.2
  let v := native D μ z.2 w.1
  rw [Kernel.prod_apply]
  refine pair_marginal _ (K v) (S.plug (.leaf A)).labels hn lName rName ha hb (by decide) ?_
  intro u
  let f := pairTest lName rName u
  change (∫ r, spinProduct (S.plug (.leaf A)).labels f r ∂followKernel D μ σ A S w) = _
  rw [followKernel_product D μ σ f (pairTest_bound _ _ _) A S hn]
  have hfalse : ∀ x, ¬keepOld x → ∀ b, f x b = 1 := by
    intro x hx b
    have h₁ : x ≠ lName := fun e => hx (e.symm ▸ (show lName ∈ oldNames by decide))
    have h₂ : x ≠ rName := fun e => hx (e.symm ▸ (show rName ∈ oldNames by decide))
    simp [f,pairTest,h₁,h₂]
  rw [Heat.Spine.nativeWeight_trimSide _ _ _ keepOld hfalse _ hS, Heat.Spine.trimSide_retime, hT]
  have ha₁ : lName ∉ A := by
    intro hh
    have he : lName ∈ A.filter (keepOld) :=
      Multiset.mem_filter.mpr ⟨hh,show lName ∈ oldNames by decide⟩
    rw [hA] at he
    exact (show lName ∉ ({aName} : Multiset N) by decide) he
  have ha₂ : rName ∉ A := by
    intro hh
    have he : rName ∈ A.filter (keepOld) :=
      Multiset.mem_filter.mpr ⟨hh,show rName ∈ oldNames by decide⟩
    rw [hA] at he
    exact (show rName ∉ ({aName} : Multiset N) by decide) he
  have hprod : (A.map (fun x => f x w.2)).prod = 1 := by
    have he := Multiset.map_congr (rfl : A = A) (fun x hx =>
      show f x w.2 = (1 : ℝ) by
        have hxl : x ≠ lName := fun e => ha₁ (e ▸ hx)
        have hxr : x ≠ rName := fun e => ha₂ (e ▸ hx)
        simp only [f,pairTest,ite_eq_right hxl,ite_eq_right hxr])
    rw [he]
    simp
  rw [hprod, one_mul]
  simp [initialStem, Heat.Spine.retimeClocks, Heat.Spine.nativeWeight, CompactForest.retimeClocks,
    CompactTree.retimeClocks, CompactTree.twig, conditionalForestTensor, conditionalTensor,
    terminalRead, f, pairTest, hq, show rName ≠ lName by decide, show (.inl right : N) ≠ lName by decide,
    show (.inl right : N) ≠ rName by decide, K, v]
  rfl

private abbrev Drec (d : Row) := trialCompleted d.D d.ht.1
private abbrev recLaw (d : Row) (σ : Times) (A : Multiset N) (S : Heat.Spine N) :=
  recordedLaw (Drec d) d.D.profile.val d.D.s σ A S
private abbrev expLaw (d : Row) (S : Heat.Spine N) := anchoredLaw d.D d.ht.1 S
private abbrev recPath (d : Row) : MarkedSample d.D.N × Record d.D.N → Sample d.D :=
  standardSKMarkedCompression ∘ Prod.fst

private theorem recPath_preserving (d : Row) (σ : Times) (A : Multiset N) (S : Heat.Spine N) :
    MeasurePreserving (recPath d) (recLaw d σ A S) (physicalLaw d.D) := by
  have h : MeasurePreserving standardSKMarkedCompression (trialNativeLaw d.D d.ht.1) (physicalLaw d.D) :=
    ⟨measurable_standardSKMarkedCompression, trialNativeLaw_compression d.D d.ht.1⟩
  exact h.comp (recordedLaw_fst _ _ _ _ _ _)

private theorem record_state_ae (d : Row) (σ : Times) (A : Multiset N) (S : Heat.Spine N)
    (hn : ((S.plug (.leaf A)).windowForks univ).Nodup) (t : Level) (ht : t ∈ stem S) :
    ∀ᵐ v ∂recLaw d σ A S, v.2.2 t = native (Drec d) d.D.profile.val (σ t) v.1.1 := by
  have h : MeasurableSet {v : MarkedSample d.D.N × Record d.D.N |
      v.2.2 t = native (Drec d) d.D.profile.val (σ t) v.1.1} :=
    measurableSet_eq_fun ((measurable_pi_apply t).comp measurable_snd.snd)
      ((measurable_anisotropicNativeObservation _ _ _).comp measurable_fst.fst)
  exact (Measure.ae_compProd_iff h).mpr (.of_forall fun w =>
    follow_state _ _ σ A S hn w t ht)

private theorem follow_anchor_integral (d : Row) (σ : Times) (S : Heat.Spine N) (A : Multiset N)
    (M : Finset N) (hM : ∀ x ∈ M, x ∈ (S.plug (.leaf A)).labels)
    (hn : (S.plug (.leaf A)).labels.Nodup)
    (F : MarkedSample d.D.N × Assignment (Configuration d.D.N) M → ℝ)
    (hF : Measurable F) {C : ℝ} (hB : ∀ z, ‖F z‖ ≤ C) :
    (∫ v, F (v.1,readRecord M v.2) ∂recLaw d σ A S) =
      ∫ v, F (v.1,readNames M ((S.retimeClocks σ).sideSpinShape A)
        ((S.retimeClocks σ).readSideSpin A v)) ∂expLaw d (S.retimeClocks σ) := by
  let S' := S.retimeClocks σ
  let _ := forestOutcomeSingleton (S := Configuration d.D.N) S'.sideShape
  let _ := outcomeSingleton (S := Configuration d.D.N) (S'.sideSpinShape A)
  let hP := anchoredLaw_probability d.D d.ht.1 S'
  let _ := S'.sideKernel_markov (Drec d) d.D.profile.val
  have hL : Integrable (fun v : MarkedSample d.D.N × Record d.D.N =>
      F (v.1,readRecord M v.2)) (recLaw d σ A S) :=
    bounded_integrable _ (hF.comp (measurable_fst.prodMk ((observe_measurable M).comp measurable_snd)))
      (fun v => hB _)
  have hMR : Measurable (fun v : AnchoredOutcome d.D S' =>
      readNames M (S'.sideSpinShape A) (S'.readSideSpin A v)) :=
    (measurable_of_finite (readNames M (S'.sideSpinShape A))).comp (S'.readSideSpin_measurable A)
  have hR : Integrable (fun v : AnchoredOutcome d.D S' =>
      F (v.1,readNames M (S'.sideSpinShape A) (S'.readSideSpin A v))) (expLaw d S') :=
    bounded_integrable _ (hF.comp (measurable_fst.prodMk hMR)) (fun v => hB _)
  unfold recLaw recordedLaw
  rw [Measure.integral_compProd hL]
  unfold expLaw anchoredLaw Heat.Spine.sideSpinLaw at hR ⊢
  rw [Measure.integral_compProd hR]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  have hF' : AEStronglyMeasurable (fun a => F (w,a))
      ((followKernel (Drec d) d.D.profile.val σ A S w).map (readRecord M)) :=
    (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  change (∫ v, F (w,readRecord M v) ∂followKernel (Drec d) d.D.profile.val σ A S w) =
    ∫ v, F (w,readNames M (S'.sideSpinShape A) (S'.readSideSpin A (w,v)))
      ∂((S'.sideKernel (Drec d) d.D.profile.val).comap Prod.fst measurable_fst) w
  rw [← integral_map (observe_measurable M).aemeasurable hF', follow_assignments d σ A S M hM hn]
  have hm : Measurable (fun v : Heat.Spine.SideOutcome d.D.N S' =>
      readNames M (S'.sideSpinShape A) (S'.readSideSpin A (w,v))) := measurable_of_finite _
  have hsec : Measurable (fun a => F (w,a)) := hF.comp (measurable_const.prodMk measurable_id)
  exact integral_map hm.aemeasurable hsec.aestronglyMeasurable

private theorem expand_named_integral {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (read : Ω → ι) (hm : Measurable read) (W : ι → Ω → ℝ)
    (hW : ∀ a, Measurable (W a)) {C : ℝ} (hB : ∀ a ω, ‖W a ω‖ ≤ C) :
    (∫ ω, W (read ω) ω ∂P) =
      ∑ a, ∫ ω, W a ω * (@ite ℝ (read ω = a) (Classical.propDecidable _) 1 0) ∂P := by
  have hsum (ω : Ω) : W (read ω) ω = ∑ a, W a ω * (@ite ℝ (read ω = a) (Classical.propDecidable _) 1 0) := by
    rw [Finset.sum_eq_single (read ω)]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  simp_rw [hsum]
  rw [integral_finsetSum]
  intro a _
  have hi : Measurable (fun ω => if read ω = a then (1 : ℝ) else 0) :=
    measurable_const.ite (hm (measurableSet_singleton a)) measurable_const
  exact bounded_integrable _ ((hW a).mul hi) (fun ω => by
    rw [norm_mul]
    exact (mul_le_mul (hB a ω) (by split_ifs <;> norm_num) (norm_nonneg _)
      ((norm_nonneg _).trans (hB a ω))).trans_eq (mul_one C))

private theorem fork_read_integral (d : Row) (S K : Heat.Spine N) (p : Level)
    (A : Multiset N) (P : CompactForest N) (c : N) (ha : c ∈ A)
    (hc : c ∈ CompactTree.forestLabels P)
    (h : S.plug (.leaf A) = K.plug (.fork p P))
    (hn : (S.plug (.leaf A)).labels.Nodup) (ho : (S.plug (.leaf A)).forward 0)
    (M : Finset N) (hM : ∀ x ∈ M, x ∈ (S.plug (.leaf A)).labels)
    (W : Assignment (Configuration d.D.N) M → RawSample d.D.N → ℝ)
    (hW : ∀ a, Measurable[anisotropicBrownianFiltration d.D.N (p : ℝ).toNNReal] (W a))
    {C : ℝ} (hB : ∀ a w, ‖W a w‖ ≤ C) :
    (∫ v, W (readNames M (S.sideSpinShape A) (S.readSideSpin A v)) v.1.1 ∂expLaw d S) =
      ∫ v, W (readNames M (K.continuationShape (.fork p P)) (K.readFork p P v)) v.1
        ∂K.forkLaw (Drec d) d.D.profile.val d.D.s p P := by
  let _ := outcomeSingleton (S := Configuration d.D.N) (S.sideSpinShape A)
  let _ := outcomeSingleton (S := Configuration d.D.N) (K.continuationShape (.fork p P))
  let _ := anchoredLaw_probability d.D d.ht.1 S
  let _ := K.forkLaw_probability (Drec d) d.D.profile.val d.D.s p P
  let _ : DecidableEq N := Classical.decEq _
  have hm (a) : Measurable (W a) := (hW a).mono ((anisotropicBrownianFiltration _).le _) le_rfl
  have hcount : ∀ x ∈ M, (S.plug (.leaf A)).labels.count x = 1 := by
    intro x hx
    exact Multiset.count_eq_one_of_mem hn (hM x hx)
  have hFocus : (S.plug (.leaf A)).focus c = some ⟨S,A⟩ :=
    S.focus_plug c A ha (S.omitsOutside_of_plug_nodup (.leaf A) hn ha)
  have hmS : Measurable (fun v : AnchoredOutcome d.D S =>
      readNames M (S.sideSpinShape A) (S.readSideSpin A v)) :=
    (measurable_of_finite (readNames M (S.sideSpinShape A))).comp (S.readSideSpin_measurable A)
  have hmK : Measurable (fun v : RawSample d.D.N × (Heat.Spine.SideOutcome d.D.N K × Heat.Spine.ForkOutcome d.D.N P) =>
      readNames M (K.continuationShape (.fork p P)) (K.readFork p P v)) :=
    (measurable_of_finite (readNames M (K.continuationShape (.fork p P)))).comp (K.readFork_measurable p P)
  rw [expand_named_integral _ _ hmS (fun a v => W a v.1.1)
        (fun a => (hm a).comp measurable_fst.fst) (fun a v => hB a v.1.1),
      expand_named_integral _ _ hmK (fun a v => W a v.1)
        (fun a => (hm a).comp measurable_fst) (fun a v => hB a v.1)]
  apply Finset.sum_congr rfl
  intro a _
  let F (r : Assignment (Configuration d.D.N) M) : ℝ := @ite ℝ (r = a) (Classical.propDecidable _) 1 0
  have h₁ := S.anchoredNamed_sideLaw (Drec d) d.D.profile.val d.D.s A M F (W a) (hm a) (hB a) hcount
  have h₂ := CompactTree.anchoredNamed_at_fork (Drec d) d.D.profile.val d.D.s K p P c hc
    (h ▸ ho) (h ▸ hn) M F (h ▸ hcount) (W a) (hW a) (hB a)
  rw [← h,CompactTree.anchoredNamed,hFocus,Option.elim_some] at h₂
  trans ∫ v, W a v.1.1 * F (readNames M (S.sideSpinShape A) (S.readSideSpin A v)) ∂expLaw d S
  · apply integral_congr_ae
    refine .of_forall fun v => ?_
    congr 1
  refine (h₁.symm.trans h₂).trans (integral_congr_ae (.of_forall fun v => ?_))
  congr 1

private theorem off_square (d : Row) (K S : Heat.Spine N) (p : Level)
    (A : Multiset N) (P : CompactForest N) (c : N) (ha : c ∈ A)
    (hc : c ∈ CompactTree.forestLabels P)
    (h : S.plug (.leaf A) = K.plug (.fork p P))
    (hn : (S.plug (.leaf A)).labels.Nodup) (ho : (S.plug (.leaf A)).forward 0)
    (hm : ∀ e, mName e ∈ CompactTree.forestLabels P)
    (hs : Scalar.separatedAtFork (mName false) (mName true) P) :
    (∫ v, (centeredDrawOverlap d.D p (offSpins (anchoredSpins d.D S A v)) -
        anchorPredictor d.D d.ht.1 p v.1.1)^2 ∂expLaw d S) = physicalThermalSquare d.D p := by
  let F (a : Assignment (Configuration d.D.N) pairOnly) (w : RawSample d.D.N) :=
    (centeredDrawOverlap d.D p (offSpins (readAssignment a)) -
      anchorPredictor d.D d.ht.1 p w)^2
  have hF (a) : Measurable[anisotropicBrownianFiltration d.D.N (p : ℝ).toNNReal] (F a) :=
    (measurable_const.sub ((nativePairRead_measurable _ _ _ _).comp
      (adapted_anisotropicNativeObservation _ _ _))).pow_const 2
  have hFb (a w) : ‖F a w‖ ≤ 16 := by
    have he := (norm_sub_le (centeredDrawOverlap d.D p (offSpins (readAssignment a)))
      (anchorPredictor d.D d.ht.1 p w)).trans
      (add_le_add (centeredDrawOverlap_bound _ _ _) (anchorPredictor_bound _ _ _ _))
    unfold F
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by norm_num)
  have hmem : ∀ x ∈ pairOnly, x ∈ (S.plug (.leaf A)).labels := by
    intro x hx
    rw [h]
    apply K.mem_plug
    simp only [pairOnly,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hm false
    · exact hm true
  have hRead := fork_read_integral d S K p A P c ha hc h hn ho pairOnly hmem F hF hFb
  have hleft (v : AnchoredOutcome d.D S) :
      F (readNames pairOnly (S.sideSpinShape A) (S.readSideSpin A v)) v.1.1 =
        (centeredDrawOverlap d.D p (offSpins (anchoredSpins d.D S A v)) -
          anchorPredictor d.D d.ht.1 p v.1.1)^2 := by
    unfold F offSpins
    rw [read_mem _ (mark_mem_pair false),read_mem _ (mark_mem_pair true)]
    rfl
  simp_rw [hleft] at hRead
  rw [hRead]
  have hn' : (CompactTree.forestLabels P).Nodup := by
    have hn' := h ▸ hn
    rw [Heat.Spine.plug_labels] at hn'
    exact (Multiset.nodup_add.mp hn').2.1
  have hO := (K.clockOrdered_plug 0 (.fork p P)).mp (h ▸ ho)
  have hP : P.forward p := hO.2.2.2
  have hlabel : forestShapeLabels (forestShapeOf P).1 = CompactTree.forestLabels P := by
    rw [← labels_realizeForest _ (forestShapeOf P).2,realize_forestShapeOf]
  let _ : DecidableEq N := Classical.decEq _
  have hcount (e) : (forestShapeLabels (forestShapeOf P).1).count (mName e) = 1 :=
    hlabel ▸ Multiset.count_eq_one_of_mem hn' (hm e)
  have hpoint (v : RawSample d.D.N × (Heat.Spine.SideOutcome d.D.N K × Heat.Spine.ForkOutcome d.D.N P)) :
      F (readNames pairOnly (K.continuationShape (.fork p P)) (K.readFork p P v)) v.1 =
        (forkResidual d.D d.ht.1 p P (mName false) (mName true) (v.1,v.2.2))^2 := by
    unfold F offSpins forkResidual forkPairTest
    have he (e) : (K.plug (.fork p P)).labels.count (mName e) = 1 :=
      Multiset.count_eq_one_of_mem (h ▸ hn) (K.mem_plug _ (hm e))
    rw [K.readFork_active p P pairOnly _ (mark_mem_pair false) (hm false) (he false),
      K.readFork_active p P pairOnly _ (mark_mem_pair true) (hm true) (he true)]
    rfl
  simp_rw [hpoint]
  have hsq := K.forkResidual_square_path d.D d.ht.1 hO.2.1 p P hP _ _ hs
    (hcount false) (hcount true) (fun _ => (1 : ℝ))
  rw [show (fun v : RawSample d.D.N × (Heat.Spine.SideOutcome d.D.N K × Heat.Spine.ForkOutcome d.D.N P) =>
      forkResidual d.D d.ht.1 p P (mName false) (mName true) (v.1,v.2.2)^2) =
    (fun v => 1 * forkResidual d.D d.ht.1 p P (mName false) (mName true) (v.1,v.2.2)^2) from
      funext fun v => (one_mul _).symm, hsq]
  let _ := K.trialSideKernel_markov d.D
  trans ∫ ω, Energy.drawThermal d.D p ω ∂Path.law d.D
  · apply integral_congr_ae
    refine .of_forall fun ω => ?_
    let w : Sample d.D := ω
    let Q := (K.trialSideKernel d.D) w
    have hQ : Q.real univ = 1 := probReal_univ
    change (∫ _ : Heat.Spine.SideOutcome d.D.N K, (1 : ℝ) ∂Q) * Energy.drawThermal d.D p ω = _
    rw [integral_const,hQ,one_smul,one_mul]
  · exact Energy.drawThermal_integral_eq d.D p

private def recordShift (d : Row) (b : Mode) (z : LongList) (r : Record d.D.N) : ℝ :=
  nativeShift d b z (r.2 (stamp 0)) (r.2 (stamp 1)) (oldSpins r.1)

private theorem recordShift_meas (d : Row) (b : Mode) (z : LongList) :
    Measurable (recordShift d b z) := by
  have hq : Measurable (fun r : Record d.D.N => r.2 (stamp 0)) :=
    (measurable_pi_apply (stamp 0)).comp measurable_snd
  have hp : Measurable (fun r : Record d.D.N => r.2 (stamp 1)) :=
    (measurable_pi_apply (stamp 1)).comp measurable_snd
  have hs : Measurable (fun r : Record d.D.N => oldSpins r.1) :=
    ((measurable_pi_apply lName).comp measurable_fst).prodMk
      ((measurable_pi_apply rName).comp measurable_fst)
  let g (r : Record d.D.N) : (Observation d.D.N × Observation d.D.N) × Path.PairSpin d.D :=
    ((r.2 (stamp 0),r.2 (stamp 1)),oldSpins r.1)
  have hg : Measurable g := (hq.prodMk hp).prodMk hs
  have e : recordShift d b z = (fun v : (Observation d.D.N × Observation d.D.N) × Path.PairSpin d.D =>
    nativeShift d b z v.1.1 v.1.2 v.2) ∘ g := rfl
  rw [e]
  exact (nativeShift_measurable d b z).comp hg

private theorem nativeShift_bound (d : Row) (hd : Data d) (b : Mode) (z : LongList) :
    ∃ C : ℝ, ∀ x w s, ‖nativeShift d b z x w s‖ ≤ C := by
  obtain ⟨C,hC⟩ := clipPredictor_bound d hd b z
  refine ⟨2*d.H*2+C, fun x w s => (norm_sub_le _ _).trans ?_⟩
  apply add_le_add
  · rw [norm_mul, Real.norm_eq_abs (centeredPairClipAt _ _ _ _ _)]
    apply mul_le_mul (centeredPairClipAt_bound _ hd.pos.1.le _ _ _) _ (norm_nonneg _) (mul_nonneg (by norm_num) hd.pos.1.le)
    cases b
    · norm_num
    · exact nativeForkPredictor_bound _ _ _ _
  · exact hC _ _ (nativeForkPredictor_bound _ _ _ _) (nativeForkPredictor_bound _ _ _ _)

private theorem recordShift_dep (d : Row) (b : Mode) (z : LongList) {T : Tree}
    (hl : lName ∈ T.labels) (hr : rName ∈ T.labels)
    (h₀ : stamp 0 ∈ T.forkNodes) (h₁ : stamp 1 ∈ T.forkNodes) :
    readAt T oldNames {stamp 0,stamp 1} (recordShift d b z) := by
  intro v w hv hw
  unfold recordShift oldSpins
  rw [hv lName (by decide) hl, hv rName (by decide) hr, hw (stamp 0) (by simp) h₀,
    hw (stamp 1) (by simp) h₁]

private theorem recordShift_ae (d : Row) (b : Mode) (z : LongList)
    (σ : Times) (S : Heat.Spine N) (A : Multiset N)
    (hn : ((S.plug (.leaf A)).windowForks univ).Nodup)
    (h₀ : σ (stamp 0) = z.2) (h₁ : b = true → σ (stamp 1) = z.1)
    (hS₀ : stamp 0 ∈ stem S) (hS₁ : stamp 1 ∈ stem S) :
    ∀ᵐ v ∂recLaw d σ A S, recordShift d b z v.2 =
      nativeShift d b z (native (Drec d) d.D.profile.val z.2 v.1.1)
        (native (Drec d) d.D.profile.val z.1 v.1.1) (oldSpins v.2.1) := by
  filter_upwards [record_state_ae d σ A S hn _ hS₀,
    record_state_ae d σ A S hn _ hS₁] with v hv₀ hv₁
  rw [h₀] at hv₀
  cases b
  · simp only [recordShift, hv₀, nativeShift, clipPredictor, Spine.test, Bool.false_eq_true, ite_false]
  · rw [h₁ rfl] at hv₁
    simp only [recordShift, hv₀, hv₁]

private theorem read_from_record (d : Row) (σ : Times) (S : Heat.Spine N) (A : Multiset N)
    (F : Record d.D.N → ℝ) (hF : Measurable F) (hS : (S.retimeClocks σ).ordered 0) :
    (∫ v, F v.2 ∂recLaw d σ A S) =
      ∫ r, F r ∂recordKernel (Drec d) d.D.profile.val σ (S.plug (.leaf A)) 0
        ∘ₘ anisotropicObservationInitialLaw (Drec d) d.D.profile.val d.D.s := by
  rw [← record_marginal _ _ _ _ _ _ hS,
    integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable]

private theorem record_law_frozen (d : Row) (σ τ : Times) (S : Heat.Spine N) (A : Multiset N)
    (v : Level) (hσ : ∀ p, p ≠ v → σ p = τ p) (hSafe : SafeAt v oldNames {stamp 0,stamp 1} S)
    (b : Mode) (z : LongList) (hU : readAt (S.plug (.leaf A)) oldNames {stamp 0,stamp 1}
      (recordShift d b z)) :
    (recLaw d σ A S).map (fun v => (v.1,recordShift d b z v.2)) =
      (recLaw d τ A S).map (fun v => (v.1,recordShift d b z v.2)) := by
  ext E hE
  have hm : Measurable (fun v : MarkedSample d.D.N × Record d.D.N => (v.1,recordShift d b z v.2)) :=
    measurable_fst.prodMk ((recordShift_meas d b z).comp measurable_snd)
  let f (a : MarkedSample d.D.N × Record d.D.N) : ℝ≥0∞ :=
    E.indicator (fun _ => 1) (a.1,recordShift d b z a.2)
  have hf : Measurable f := (measurable_const.indicator hE).comp hm
  rw [Measure.map_apply hm hE, Measure.map_apply hm hE]
  rw [← lintegral_indicator_one (hE.preimage hm), ← lintegral_indicator_one (hE.preimage hm)]
  change (∫⁻ v, f v ∂recLaw d σ A S) = ∫⁻ v, f v ∂recLaw d τ A S
  simp only [recordedLaw, Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro w
  exact follow_freeze (Drec d) d.D.profile.val σ τ hσ oldNames _ A S hSafe w _
    (hf.comp (measurable_const.prodMk measurable_id))
    (fun r r' hr ht => congrArg (fun x => E.indicator (fun _ => 1) (w,x)) (hU r r' hr ht))

private theorem frozen_integral (d : Row) (σ τ : Times) (S : Heat.Spine N) (A : Multiset N)
    (v : Level) (hσ : ∀ p, p ≠ v → σ p = τ p) (hSafe : SafeAt v oldNames {stamp 0,stamp 1} S)
    (b : Mode) (z : LongList) (hU : readAt (S.plug (.leaf A)) oldNames {stamp 0,stamp 1}
      (recordShift d b z))
    (F : MarkedSample d.D.N × ℝ → ℝ) (hF : Measurable F) :
    (∫ v, F (v.1, recordShift d b z v.2) ∂recLaw d σ A S) =
      ∫ v, F (v.1, recordShift d b z v.2) ∂recLaw d τ A S := by
  have hm : Measurable (fun v : MarkedSample d.D.N × Record d.D.N => (v.1,recordShift d b z v.2)) :=
    measurable_fst.prodMk ((recordShift_meas d b z).comp measurable_snd)
  rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable,
    record_law_frozen d σ τ S A v hσ hSafe b z hU,
    integral_map hm.aemeasurable hF.aestronglyMeasurable]

private theorem clip_sq_native (d : Row) (b : Mode) (z : LongList) (hz : Good d z) (hc : Clip d) :
    (∫ w, ∫ s, nativeShift d b z (native (Drec d) d.D.profile.val z.2 w.1)
        (native (Drec d) d.D.profile.val z.1 w.1) s ^ 2
        ∂(nativeTerminal d.D d.ht.1 z.2 ×ₖ nativeTerminal d.D d.ht.1 z.2)
          (native (Drec d) d.D.profile.val z.2 w.1) ∂trialNativeLaw d.D d.ht.1) ≤ loss d b z ^ 2 := by
  obtain ⟨hi, hb⟩ := hc b z hz false
  let K := terminalKernel d.D z.2 ×ₖ terminalKernel d.D z.2
  let F (w : Sample d.D × Path.PairSpin d.D) := Spine.shifted d b z false w ^ 2
  have hK : IsMarkovKernel (terminalKernel d.D z.2) :=
    vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  have hP : IsProbabilityMeasure (physicalLaw d.D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hC : MeasurePreserving standardSKMarkedCompression (trialNativeLaw d.D d.ht.1) (physicalLaw d.D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression d.D d.ht.1⟩
  change Integrable F (physicalLaw d.D ⊗ₘ K) at hi
  change (∫ w, F w ∂physicalLaw d.D ⊗ₘ K) ≤ _ at hb
  rw [Measure.integral_compProd hi] at hb
  have hm : AEStronglyMeasurable (fun w => ∫ s, F (w,s) ∂K w) (physicalLaw d.D) :=
    hi.integral_compProd.aestronglyMeasurable
  have hmap := integral_map hC.measurable.aemeasurable (hC.map_eq.symm ▸ hm)
  rw [hC.map_eq] at hmap
  rw [hmap] at hb
  refine le_trans (le_of_eq ?_) hb
  apply integral_congr_ae
  filter_upwards [nativeTerminal_ae_eq_trialKernel d.D d.ht.1 z.2,
    nativeForkPredictor_ae d.D d.ht.1 z.2, nativeForkPredictor_ae d.D d.ht.1 z.1] with w hw hq hp
  change nativeTerminal d.D d.ht.1 z.2 (native (Drec d) d.D.profile.val z.2 w.1) =
    terminalKernel d.D z.2 (standardSKMarkedCompression w) at hw
  simp only [K, Kernel.prod_apply, hw]
  apply integral_congr_ae
  exact .of_forall fun s => by simp [F, Spine.shifted, nativeShift, clipPredictor, hq, hp]

private theorem original_record_sq (d : Row) (b : Mode) (z : LongList) (hz : Good d z) (hc : Clip d)
    (hd : Data d) (σ : Times) (S : Heat.Spine N) (A : Multiset N)
    (hn : (S.plug (.leaf A)).labels.Nodup) (hnc : ((S.plug (.leaf A)).windowForks univ).Nodup)
    (hs : (S.retimeClocks σ).sideOrdered) (h₀ : σ (stamp 0) = z.2)
    (h₁ : b = true → σ (stamp 1) = z.1) (hS₀ : stamp 0 ∈ stem S) (hS₁ : stamp 1 ∈ stem S)
    (ht : S.trimSide (keepOld) = initialStem)
    (hA : A.filter (keepOld) = {aName})
    (hl : lName ∈ (S.plug (.leaf A)).labels) (hr : rName ∈ (S.plug (.leaf A)).labels) :
    (∫ v, recordShift d b z v.2 ^ 2 ∂recLaw d σ A S) ≤ loss d b z ^ 2 := by
  obtain ⟨C,hC⟩ := nativeShift_bound d hd b z
  have hF : Integrable (fun v : MarkedSample d.D.N × Record d.D.N => recordShift d b z v.2 ^ 2)
      (recLaw d σ A S) :=
    bounded_integrable _ (((recordShift_meas d b z).comp measurable_snd).pow_const 2)
      (fun v => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hC _ _ _) 2))
  unfold recLaw recordedLaw
  rw [Measure.integral_compProd hF]
  refine le_trans (le_of_eq ?_) (clip_sq_native d b z hz hc)
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  let f (s : Path.PairSpin d.D) :=
    nativeShift d b z (native (Drec d) d.D.profile.val z.2 w.1)
      (native (Drec d) d.D.profile.val z.1 w.1) s ^ 2
  have hf : Measurable f := measurable_of_finite _
  calc
    _ = ∫ r, f (oldSpins r.1) ∂followKernel (Drec d) d.D.profile.val σ A S w := by
      apply integral_congr_ae
      filter_upwards [follow_state _ _ σ A S hnc w _ hS₀, follow_state _ _ σ A S hnc w _ hS₁]
        with r hq hp
      rw [h₀] at hq
      cases b
      · simp only [recordShift, hq, f, nativeShift, clipPredictor, Spine.test, Bool.false_eq_true, ite_false]
      · rw [h₁ rfl] at hp
        simp only [recordShift, hq,hp,f]
    _ = _ := by
      have hm : Measurable (fun r : Record d.D.N => oldSpins r.1) :=
        ((measurable_pi_apply lName).comp measurable_fst).prodMk
          ((measurable_pi_apply rName).comp measurable_fst)
      rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
        original_pair_marginal d σ z S A hn hs hl hr ht hA h₀]

private theorem offSpin_meas (d : Row) (y : Level) :
    Measurable (fun r : Record d.D.N => centeredDrawOverlap d.D y (offSpins r.1)) :=
  (measurable_of_finite (centeredDrawOverlap d.D y)).comp
    (((measurable_pi_apply (mName false)).comp measurable_fst).prodMk
      ((measurable_pi_apply (mName true)).comp measurable_fst))

private theorem shift_payoff_read (d : Row) (hd : Data d) (b : Mode) (z : LongList)
    (r : Rte) (hro : ¬old r) (σ : Times) (S : Heat.Spine N) (A : Multiset N) (y : Level)
    (hT : r.tree = S.plug (.leaf A))
    (hn : (S.plug (.leaf A)).labels.Nodup) (hnc : ((S.plug (.leaf A)).windowForks univ).Nodup)
    (ha : aName ∈ A) (ho : (r.tree.retimeClocks σ).forward 0)
    (hm : ∀ x ∈ kept, x ∈ (S.plug (.leaf A)).labels)
    (hs : ¬(r.tree.retimeClocks σ).shareLeaf (mName false) (mName true))
    (hy : (r.tree.retimeClocks σ).sharedLevel (mName false) (mName true) = y)
    (h₀ : σ (stamp 0) = z.2) (h₁ : b = true → σ (stamp 1) = z.1)
    (hS₀ : stamp 0 ∈ stem S) (hS₁ : stamp 1 ∈ stem S) :
    payoff d b r z (r.tree.retimeClocks σ) .clipError =
      ∫ v, recordShift d b z v.2 * centeredDrawOverlap d.D y (offSpins v.2.1) ∂recLaw d σ A S := by
  let S' := S.retimeClocks σ
  let T := S'.plug (.leaf A)
  have he : r.tree.retimeClocks σ = T := (congrArg (CompactTree.retimeClocks σ) hT).trans
    (Heat.Spine.retime_plug σ S (.leaf A))
  have heL : T.labels = (S.plug (.leaf A)).labels := by rw [← he, CompactTree.retime_labels, hT]
  have hTn : T.labels.Nodup := heL.symm ▸ hn
  have hTm : ∀ x ∈ kept, x ∈ T.labels := heL.symm ▸ hm
  have hhro : (old r) = False := propext ⟨hro, False.elim⟩
  rw [he] at ho hs hy
  simp only [payoff, hhro, he]
  rw [predict_read d b z y S' A ha hTn ho hTm hs hy,
    prefixPayoff_read d hd b z y S' A ha hTn ho
      (fun e => hTm _ (mark_mem_kept e)) hs hy]
  let F₁ (v : AnchoredOutcome d.D S') :=
    centeredPairClipAt d.D d.H z.2 (anchoredSpins d.D S' A v lName) (anchoredSpins d.D S' A v rName) *
      (if b then anchorPredictor d.D d.ht.1 z.1 v.1.1 else 1)
  let F₂ (v : AnchoredOutcome d.D S') :=
    clipPredictor d b z (anchorPredictor d.D d.ht.1 z.2 v.1.1) (anchorPredictor d.D d.ht.1 z.1 v.1.1)
  let X (v : AnchoredOutcome d.D S') := centeredDrawOverlap d.D y (offSpins (anchoredSpins d.D S' A v))
  let _ := anchoredLaw_probability d.D d.ht.1 S'
  have hm₀ : Measurable X := (measurable_of_finite (centeredDrawOverlap d.D y)).comp
    ((anchoredSpins_measurable d.D S' A (mName false)).prodMk (anchoredSpins_measurable d.D S' A (mName true)))
  have hm₁ : Measurable F₁ := ((measurable_of_finite (fun s : Path.PairSpin d.D =>
    centeredPairClipAt d.D d.H z.2 s.1 s.2)).comp
    ((anchoredSpins_measurable d.D S' A lName).prodMk (anchoredSpins_measurable d.D S' A rName))).mul
    (by cases b <;> first | exact measurable_const | exact (anchorPredictor_measurable _ _ _).comp measurable_fst.fst)
  have hm₂ : Measurable F₂ := (clipPredictor_measurable d b z).comp
    (((anchorPredictor_measurable _ _ _).comp measurable_fst.fst).prodMk
      ((anchorPredictor_measurable _ _ _).comp measurable_fst.fst))
  obtain ⟨C,hC⟩ := clipPredictor_bound d hd b z
  have hB₁ (v) : ‖F₁ v‖ ≤ 4*d.H := by
    have hb : ‖(if b then anchorPredictor d.D d.ht.1 z.1 v.1.1 else 1)‖ ≤ 2 := by
      cases b <;> first | exact anchorPredictor_bound _ _ _ _ | norm_num
    unfold F₁
    rw [norm_mul,Real.norm_eq_abs]
    exact (mul_le_mul (centeredPairClipAt_bound _ hd.pos.1.le _ _ _) hb (norm_nonneg _)
      (mul_nonneg (by norm_num) hd.pos.1.le)).trans_eq (by ring)
  have hi₁ : Integrable (fun v => F₁ v * X v) (expLaw d S') :=
    bounded_integrable _ (hm₁.mul hm₀) (C := (4*d.H)*2)
      (fun v => (norm_mul _ _).trans_le (mul_le_mul (hB₁ v) (centeredDrawOverlap_bound _ _ _)
        (norm_nonneg _) (mul_nonneg (by norm_num) hd.pos.1.le)))
  have hi₂ : Integrable (fun v => F₂ v * X v) (expLaw d S') :=
    bounded_integrable _ (hm₂.mul hm₀) (C := C*2)
      (fun v => (norm_mul _ _).trans_le (mul_le_mul (hC _ _
        (anchorPredictor_bound _ _ _ _) (anchorPredictor_bound _ _ _ _)) (centeredDrawOverlap_bound _ _ _)
        (norm_nonneg _) ((norm_nonneg _).trans (hC 0 0 (by norm_num) (by norm_num)))))
  change (∫ v, F₁ v * X v ∂expLaw d S') - (∫ v, F₂ v * X v ∂expLaw d S') = _
  rw [← integral_sub hi₁ hi₂]
  let H (v : MarkedSample d.D.N × Assignment (Configuration d.D.N) kept) :=
    nativeShift d b z (native (Drec d) d.D.profile.val z.2 v.1.1)
      (native (Drec d) d.D.profile.val z.1 v.1.1) (oldSpins (readAssignment v.2)) *
      centeredDrawOverlap d.D y (offSpins (readAssignment v.2))
  have hHm : Measurable H := ((nativeShift_measurable d b z).comp
    ((((measurable_anisotropicNativeObservation _ _ _).comp measurable_fst.fst).prodMk
      ((measurable_anisotropicNativeObservation _ _ _).comp measurable_fst.fst)).prodMk
      ((measurable_of_finite (fun a : Assignment (Configuration d.D.N) kept =>
        oldSpins (readAssignment a))).comp measurable_snd))).mul
    ((measurable_of_finite (fun a : Assignment (Configuration d.D.N) kept =>
      centeredDrawOverlap d.D y (offSpins (readAssignment a)))).comp measurable_snd)
  obtain ⟨B,hB⟩ := nativeShift_bound d hd b z
  have hHb : ∀ v, ‖H v‖ ≤ B*2 := fun v => (norm_mul _ _).trans_le
    (mul_le_mul (hB _ _ _) (centeredDrawOverlap_bound _ _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hB 0 0 default)))
  trans ∫ v, H (v.1,readNames kept (S'.sideSpinShape A) (S'.readSideSpin A v)) ∂expLaw d S'
  · apply integral_congr_ae (.of_forall fun v => ?_)
    unfold H oldSpins offSpins X F₁ F₂ nativeShift
    rw [read_mem _ old_mem_kept.1, read_mem _ old_mem_kept.2, read_mem _ (mark_mem_kept false),
      read_mem _ (mark_mem_kept true), sub_mul]
    rfl
  · rw [← follow_anchor_integral d σ S A kept hm hn H hHm hHb]
    apply integral_congr_ae
    filter_upwards [recordShift_ae d b z σ S A hnc h₀ h₁ hS₀ hS₁] with v hv
    unfold H oldSpins offSpins
    rw [read_mem _ old_mem_kept.1, read_mem _ old_mem_kept.2, read_mem _ (mark_mem_kept false),
      read_mem _ (mark_mem_kept true), hv]
    rfl

private theorem recorded_off_square (d : Row) (σ : Times) (S K : Heat.Spine N) (A : Multiset N)
    (P : CompactForest N) (c : N) (hc : c ∈ A) (hcP : c ∈ CompactTree.forestLabels P)
    (q : Level) (hn : (S.plug (.leaf A)).labels.Nodup) (ho : ((S.plug (.leaf A)).retimeClocks σ).forward 0)
    (hEq : (S.plug (.leaf A)).retimeClocks σ = K.plug (.fork (σ q) P))
    (hm : ∀ e, mName e ∈ CompactTree.forestLabels P)
    (hs : Scalar.separatedAtFork (mName false) (mName true) P) :
    (∫ v, (centeredDrawOverlap d.D (σ q) (offSpins v.2.1) -
        centeredSelf d.D (σ q) (recPath d v))^2 ∂recLaw d σ A S) = physicalThermalSquare d.D (σ q) := by
  let S' := S.retimeClocks σ
  let y := σ q
  have hE : S'.plug (.leaf A) = K.plug (.fork y P) :=
    (Heat.Spine.retime_plug σ S (.leaf A)).symm.trans hEq
  have ho' : (S'.plug (.leaf A)).forward 0 := Heat.Spine.retime_plug σ S (.leaf A) ▸ ho
  have hn' : (S'.plug (.leaf A)).labels.Nodup := by
    rw [← show (S.plug (.leaf A)).retimeClocks σ = S'.plug (.leaf A) from Heat.Spine.retime_plug σ S (.leaf A),
      CompactTree.retime_labels]
    exact hn
  let F (v : MarkedSample d.D.N × Assignment (Configuration d.D.N) pairOnly) :=
    (centeredDrawOverlap d.D y (offSpins (readAssignment v.2)) - anchorPredictor d.D d.ht.1 y v.1.1)^2
  have hM : ∀ a ∈ pairOnly, a ∈ (S.plug (.leaf A)).labels := by
    intro a ha
    rw [← CompactTree.retime_labels σ, hEq]
    apply K.mem_plug
    simp only [pairOnly,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hm false
    · exact hm true
  have hf : Measurable F := (((measurable_of_finite (fun a : Assignment (Configuration d.D.N) pairOnly =>
    centeredDrawOverlap d.D y (offSpins (readAssignment a)))).comp measurable_snd).sub
    ((anchorPredictor_measurable _ _ _).comp measurable_fst.fst)).pow_const 2
  have hb (v) : ‖F v‖ ≤ 16 := by
    unfold F
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
      (centeredDrawOverlap_bound _ _ _) (anchorPredictor_bound _ _ _ _))) 2).trans_eq (by norm_num)
  trans ∫ v, F (v.1, readRecord pairOnly v.2) ∂recLaw d σ A S
  · apply integral_congr_ae
    have hN := (recordedLaw_fst (Drec d) d.D.profile.val d.D.s σ A S).quasiMeasurePreserving.ae
      (nativeForkPredictor_ae d.D d.ht.1 y)
    filter_upwards [hN] with v hv
    unfold F offSpins
    rw [read_mem _ (mark_mem_pair false),read_mem _ (mark_mem_pair true)]
    change (_ - centeredSelf d.D y (recPath d v))^2 = (_ - anchorPredictor d.D d.ht.1 y v.1.1)^2
    have hb' : anchorPredictor d.D d.ht.1 y v.1.1 = centeredSelf d.D y (recPath d v) := hv
    exact congrArg (fun b => (centeredDrawOverlap d.D y (offSpins v.2.1) - b)^2) hb'.symm
  rw [follow_anchor_integral d σ S A pairOnly hM hn F hf hb]
  refine (integral_congr_ae (.of_forall fun v => ?_)).trans
    (off_square d K S' y A P c hc hcP hE hn' ho' hm hs)
  unfold F offSpins
  rw [read_mem _ (mark_mem_pair false),read_mem _ (mark_mem_pair true)]
  rfl

mutual
private theorem reduced_step (x : N) (u a : Level) (T : Tree) {s : Step Tree}
    (hs : s ∈ steps x u a T) (ho : T.Reduced) : s.result.Reduced := by
  cases T with
  | leaf M =>
    simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact Multiset.cons_ne_zero
    · exact ⟨by simp [CompactForest.length],ho,Multiset.cons_ne_zero,trivial⟩
  | fork p P =>
    simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with ⟨s,hs,rfl⟩ | rfl | rfl
    · obtain ⟨hL,hR⟩ := reduced_forestStep x u p P hs ho.2
      exact ⟨hL.symm ▸ ho.1,hR⟩
    · refine ⟨?_,Multiset.cons_ne_zero,ho.2⟩
      change 2 ≤ 1 + P.length
      have := ho.1
      omega
    · exact ⟨by simp [CompactForest.length],ho,Multiset.cons_ne_zero,trivial⟩
termination_by structural T

private theorem reduced_forestStep (x : N) (u a : Level) (P : CompactForest N)
    {s : Step (CompactForest N)} (hs : s ∈ forestSteps x u a P)
    (ho : CompactTree.ReducedForest P) :
    s.result.length = P.length ∧ CompactTree.ReducedForest s.result := by
  cases P with
  | nil => simp [forestSteps] at hs
  | cons T P =>
    simp only [forestSteps, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩
    · exact ⟨rfl,reduced_step x u a T hs ho.1,ho.2⟩
    · obtain ⟨hL,hR⟩ := reduced_forestStep x u a P hs ho.2
      exact ⟨congrArg (1+·) hL,ho.1,hR⟩
termination_by structural P
end

private theorem reduced_route (a : Level) (xs : List (N × Level)) (T : Tree) (r : Rte)
    (hr : r ∈ routes a xs T) (ho : T.Reduced) : r.tree.Reduced := by
  induction xs generalizing T r with
  | nil =>
    simp only [routes,List.mem_singleton] at hr
    subst r
    exact ho
  | cons b xs ih =>
    obtain ⟨x,u⟩ := b
    rw [routes] at hr
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hr
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp h
    exact ih _ R hR (reduced_step x u a T hs ho)

private theorem reduced_child (L R : CompactForest N) (T : Tree)
    (h : CompactTree.ReducedForest (L.append (.cons T R))) : T.Reduced := by
  cases L with
  | nil => exact h.1
  | cons U L => exact reduced_child L R T h.2
termination_by structural L

private theorem reduced_inside (S : Heat.Spine N) (T : Tree) (h : (S.plug T).Reduced) : T.Reduced := by
  induction S with
  | hole => exact h
  | fork p L S R ih => exact ih (reduced_child L R (S.plug T) h.2)

private theorem sep_of_children (P : CompactForest N) (x y : N)
    (hn : (CompactTree.forestLabels P).Nodup) {U V : Tree} (hU : U ∈ P.trees)
    (hV : V ∈ P.trees) (hUV : U ≠ V) (hx : x ∈ U.labels) (hy : y ∈ V.labels) :
    Scalar.separatedAtFork x y P := by
  have hsep (W : Tree) (hW : W ∈ P.trees) : ¬(x ∈ W.labels ∧ y ∈ W.labels) :=
    fun h => hUV ((CompactForest.unique_label_child hn hU hW hx h.1).trans
      (CompactForest.unique_label_child hn hW hV h.2 hy))
  clear hU hV hUV hx hy hn
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => trivial
  | cons T P _ ih =>
    exact ⟨hsep T (List.mem_cons_self ..), ih (fun W hW => hsep _ (List.mem_cons_of_mem _ hW))⟩

private theorem sep_retime (σ : Times) (P : CompactForest N) (x y : N)
    (h : Scalar.separatedAtFork x y P) : Scalar.separatedAtFork x y (P.retimeClocks σ) := by
  cases P with
  | nil => trivial
  | cons T P =>
    exact ⟨by simpa only [CompactTree.retime_labels] using h.1, sep_retime σ P x y h.2⟩
termination_by structural P

private theorem stem_attach_mem (S T : Heat.Spine N) (p : Level) (hp : p ∈ stem T) :
    p ∈ stem (S.attach T) := by
  induction S with
  | hole => exact hp
  | fork q L S R ih => exact Set.mem_insert_of_mem _ ih

private theorem absent_excludes (v : Level) (S : Heat.Spine N) (T : Tree)
    (h : v ∉ (S.plug T).forkNodes) : S.excludesClock v := by
  induction S with
  | hole => trivial
  | fork p L S R ih =>
    simp only [Heat.Spine.plug,CompactTree.forkNodes,CompactForest.forkNodes_append,
      CompactTree.forestForkNodes,Finset.mem_insert,Finset.mem_union,not_or] at h
    exact ⟨h.1,h.2.1,ih h.2.2.1,h.2.2.2⟩

private theorem panel_carrier (r : Rte) (hr : r ∈ panels) (hro : ¬old r) :
    ∃ (K S : Heat.Spine N) (P : CompactForest N) (A : Multiset N) (c : N),
      r.tree = K.plug (.fork (split r) P) ∧ r.tree = S.plug (.leaf A) ∧
      c ∈ A ∧ c ∈ CompactTree.forestLabels P ∧ split r ∈ stem S ∧
      SafeAt (split r) oldNames {stamp 0,stamp 1} S ∧
      (∀ e, mName e ∈ CompactTree.forestLabels P) ∧
      Scalar.separatedAtFork (mName false) (mName true) P := by
  obtain ⟨hr',hl⟩ := List.mem_filter.mp hr
  have hL : live r := of_decide_eq_true hl
  have hn := base_nodup r hr'
  have hnc := route_unique_clocks initial_unused hr' initial_clocks
  have hm := (base_mem r hr').2.2.2
  obtain ⟨K,v,P,U,V,hT,hU,hV,hUV,hx,hy,hv⟩ :=
    CompactTree.splitPair_fork r.tree hn (hm false) (hm true) hL.1
  change split r = v at hv
  subst v
  have hv := free_stamp r hr' (fresh_split r hr hro)
  have hPf : P ≠ .nil := by
    intro h
    simp [h, CompactForest.trees] at hU
  obtain ⟨L,B,R,hB,hOld,hClock⟩ := removed_branches r hr' hv.2.2.1 hv.2.2.2 K P hT hPf
  have hnP : (CompactTree.forestLabels P).Nodup := by
    rw [hT, Heat.Spine.plug_labels] at hn
    exact (Multiset.nodup_add.mp hn).2.1
  have hmP : ∀ e, mName e ∈ CompactTree.forestLabels P := by
    intro e
    apply (CompactForest.label_mem_trees _ _).2
    cases e
    · exact ⟨U,hU,hx⟩
    · exact ⟨V,hV,hy⟩
  have hred := reduced_route 0 insertions Spine.initial r hr' (by
    rw [initial_eq]
    exact ⟨by decide,Multiset.cons_ne_zero,Multiset.cons_ne_zero,
      ⟨by decide,Multiset.cons_ne_zero,Multiset.cons_ne_zero,trivial⟩,trivial⟩)
  rw [hT,hB] at hred
  have hredB := reduced_child L R B (reduced_inside K _ hred).2
  obtain ⟨c,hc⟩ := Multiset.exists_mem_of_ne_zero (CompactTree.reduced_labels_ne_zero hredB)
  have hNB : B.labels.Nodup := by
    rw [hB,Heat.Spine.append_labels,CompactTree.forestLabels] at hnP
    exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnP).2.1).1
  obtain ⟨F,_,he,hcA,_⟩ := B.focus_of_nodup c hNB hc
  let S := K.attach (.fork (split r) L F.stem R)
  have hPlug : r.tree = S.plug (.leaf F.terminal) := by
    rw [hT,hB,he]
    exact (Heat.Spine.attach_plug K (.fork (split r) L F.stem R) (.leaf F.terminal)).symm
  have hvK : K.excludesClock (split r) := outside_unique _ _ _ (hT ▸ hnc) (Finset.mem_insert_self ..)
  have hnF := hT ▸ hnc
  rw [hB,window_plug,CompactTree.windowForks,ite_eq_left (Set.mem_univ _),Multiset.add_cons,
    Multiset.nodup_cons,CompactForest.windowForks_append,CompactForest.windowForks] at hnF
  have hvL : split r ∉ CompactTree.forestForkNodes L := fun h => hnF.1
    (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl (window_forest_mem h)))))
  have hvR : split r ∉ CompactTree.forestForkNodes R := fun h => hnF.1
    (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_add.mpr (Or.inr (window_forest_mem h)))))))
  have hvB : split r ∉ B.forkNodes := fun h => hnF.1
    (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_add.mpr (Or.inl (window_mem h)))))))
  have hvF : F.stem.excludesClock (split r) := absent_excludes _ _ _ (he ▸ hvB)
  refine ⟨K,S,P,F.terminal,c,hT,hPlug,hcA,?_,stem_attach_mem _ _ _ (Set.mem_insert ..),?_,
    hmP,sep_of_children P _ _ hnP hU hV hUV hx hy⟩
  · rw [hB,Heat.Spine.append_labels,CompactTree.forestLabels]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl hc)))
  · exact safe_attach K _ hvK ⟨hvL,hvR,safe_of_excludes _ hvF,fun _ =>
      ⟨hOld,fun t ht => ⟨by
        rcases Finset.mem_insert.mp ht with he | he
        · exact he.symm ▸ Ne.symm hv.2.2.1
        · exact (Finset.mem_singleton.mp he).symm ▸ Ne.symm hv.2.2.2,
        hClock t ht⟩⟩⟩

private theorem priced_difference {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U X B : Ω → ℝ) (u x b : ℝ) (he : 0 ≤ u)
    (hU : Measurable U) (hX : Measurable X) (hB : Measurable B)
    (hbu : ∀ ω, ‖U ω‖ ≤ x) (hbX : ∀ ω, ‖X ω‖ ≤ b) (hbB : ∀ ω, ‖B ω‖ ≤ b)
    (hSq : (∫ ω, U ω ^ 2 ∂P) ≤ u^2) :
    |(∫ ω, U ω * X ω ∂P) - ∫ ω, U ω * B ω ∂P| ≤
      u * Real.sqrt (∫ ω, (X ω - B ω)^2 ∂P) := by
  have hx : 0 ≤ x := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (norm_nonneg _).trans (hbu ω)
  have hiX : Integrable (fun ω => U ω * X ω) P := bounded_integrable P (hU.fun_mul hX) (fun ω => (norm_mul _ _).trans_le
    (mul_le_mul (hbu ω) (hbX ω) (norm_nonneg _) hx))
  have hiB : Integrable (fun ω => U ω * B ω) P := bounded_integrable P (hU.fun_mul hB) (fun ω => (norm_mul _ _).trans_le
    (mul_le_mul (hbu ω) (hbB ω) (norm_nonneg _) hx))
  rw [← integral_sub hiX hiB]
  simp_rw [← mul_sub]
  have h := Energy.weighted_real_mul_abs_le (P := P)
    (H := fun _ => (1 : ℝ)) (F := U) (G := fun ω => X ω - B ω)
    (memLp_const 1) (.of_forall fun _ => zero_le_one)
    (MemLp.of_bound hU.aestronglyMeasurable x (.of_forall hbu))
    (MemLp.of_bound (hX.sub hB).aestronglyMeasurable (b+b)
      (.of_forall fun ω => (norm_sub_le _ _).trans (add_le_add (hbX ω) (hbB ω))))
  simp only [one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact (Real.sqrt_le_sqrt hSq).trans_eq (Real.sqrt_sq he)

private theorem retimed_focus_order (σ : Times) (S : Heat.Spine N) (A : Multiset N)
    (h : ((S.plug (.leaf A)).retimeClocks σ).forward 0) :
    (S.retimeClocks σ).ordered 0 ∧ (S.retimeClocks σ).sideOrdered := by
  rw [Heat.Spine.retime_plug] at h
  have he := (Heat.Spine.clockOrdered_plug _ _ _).mp h
  exact ⟨he.1, he.2.1⟩

private theorem panel_track (d : Row) (hd : Data d) (hclip : Clip d)
    (b : Mode) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) (r : Rte) (hr : r ∈ panels) (hro : ¬old r)
    (z : LongList) (hz : Good d z) (u : Slots r) :
    Track d (loss d b z) (Spine.weight d b h r u z) (integrand d b h r u .clipError z) := by
  let σ := assign d b h r u z
  let c := Spine.weight d b h r u z
  have he := loss_nonneg d hd b z
  by_cases hactive : ∃ y, c y ≠ 0
  swap
  · apply zero_track d _ he _ _
    refine .of_forall fun y => ?_
    have hy : c y = 0 := by_contra fun hn => hactive ⟨y,hn⟩
    change c y * payoff d b r z (r.tree.retimeClocks (σ y)) .clipError = 0
    rw [hy, zero_mul]
  obtain ⟨y₀,hy₀⟩ := hactive
  obtain ⟨hr',hlive⟩ := List.mem_filter.mp hr
  have hlive : live r := of_decide_eq_true hlive
  have hv := fresh_split r hr hro
  have hn := base_nodup r hr'
  have hnc := route_unique_clocks initial_unused hr' initial_clocks
  obtain ⟨ha,hl,hR,hm⟩ := base_mem r hr'
  obtain ⟨O,_,hO,hAa,_⟩ := r.tree.focus_of_nodup aName hn ha
  obtain ⟨htO,hAO⟩ := anchor_trim r hr' O.stem O.terminal hO hAa
  obtain ⟨hO₀,hO₁⟩ := anchor_stem O.stem htO
  obtain ⟨K,S,P,A,a,hK,hS,haA,haP,hstem,hSafe,hmp,hsep⟩ := panel_carrier r hr hro
  have hOrdered (y : Level) (hy : c y ≠ 0) : (r.tree.retimeClocks (σ y)).forward 0 :=
    assign_forward d b h hh r u z hz y hr' hv hy
  have ho (y : Level) (hy : c y ≠ 0) : ((S.retimeClocks (σ y)).ordered 0) :=
    (retimed_focus_order _ S A (hS ▸ hOrdered y hy)).1
  have hoo (y : Level) (hy : c y ≠ 0) :
      (O.stem.retimeClocks (σ y)).ordered 0 ∧ (O.stem.retimeClocks (σ y)).sideOrdered :=
    retimed_focus_order _ O.stem O.terminal (hO ▸ hOrdered y hy)
  have h₀ (y : Level) : σ y (stamp 0) = z.2 := (old_clock_assign d b h r u z y).1
  have h₁ (y : Level) : b = true → σ y (stamp 1) = z.1 := by
    intro hb
    exact (old_clock_assign d b h r u z y).2.trans (by simp [clockAt,hb])
  have hsplit (y : Level) : σ y (split r) = y := by
    have hne := free_stamp r hr' hv
    exact by simp [σ,assign,hne.2.2.1,hne.2.2.2]
  have hRet (y : Level) (hy : c y ≠ 0) (F : Record d.D.N → ℝ) (hF : Measurable F) :
      (∫ v, F v.2 ∂recLaw d (σ y) A S) =
        ∫ v, F v.2 ∂recLaw d (σ y) O.terminal O.stem := by
    rw [read_from_record d _ _ _ _ hF (ho y hy), read_from_record d _ _ _ _ hF (hoo y hy).1,
      ← hS, ← hO]
  let U := recordShift d b z
  have hmU : Measurable U := recordShift_meas d b z
  obtain ⟨C,hC⟩ := nativeShift_bound d hd b z
  have hU (v : Record d.D.N) : ‖U v‖ ≤ C := hC _ _ _
  have hqmem : stamp 0 ∈ r.tree.forkNodes := hO.symm ▸ stem_slot O.stem (.leaf O.terminal) hO₀
  have hpmem : stamp 1 ∈ r.tree.forkNodes := hO.symm ▸ stem_slot O.stem (.leaf O.terminal) hO₁
  have hdep : readAt (S.plug (.leaf A)) oldNames {stamp 0, stamp 1} U :=
    recordShift_dep d b z (hS ▸ hl) (hS ▸ hR) (hS ▸ hqmem) (hS ▸ hpmem)
  have hSq (y : Level) (hy : c y ≠ 0) :
      (∫ v, U v.2 ^ 2 ∂recLaw d (σ y) A S) ≤ loss d b z ^ 2 := by
    rw [hRet y hy _ (hmU.pow_const 2)]
    exact original_record_sq d b z hz hclip hd _ O.stem O.terminal
      (hO ▸ hn) (hO ▸ hnc) (hoo y hy).2 (h₀ y) (h₁ y) hO₀ hO₁ htO hAO (hO ▸ hl) (hO ▸ hR)
  let μ := recLaw d (σ y₀) A S
  refine ⟨MarkedSample d.D.N × Record d.D.N, inferInstance, μ, recPath d, fun ω => U ω.2,
    inferInstance, recPath_preserving d _ _ _, hmU.comp measurable_snd, ?_, hSq y₀ hy₀, ?_⟩
  · exact bounded_integrable _ ((hmU.comp measurable_snd).pow_const 2)
      (fun v => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hU _) 2))
  refine .of_forall fun y => ?_
  let B (v : MarkedSample d.D.N × Record d.D.N) := centeredSelf d.D y (recPath d v)
  have hB : Measurable B := (centered_meas d y).comp (recPath_preserving d (σ y₀) A S).measurable
  have hbB (v) : ‖B v‖ ≤ 2 := (actualCenteredSelf_abs_le d.D y _).trans (by norm_num)
  have hC₀ := (norm_nonneg _).trans (hU (emptyRecord d.D.N))
  refine ⟨bounded_integrable _ ((hmU.comp measurable_snd).mul hB) (C := C*2)
      (fun v => (norm_mul _ _).trans_le (mul_le_mul (hU _) (hbB v) (norm_nonneg _) hC₀)),?_⟩
  by_cases hy : c y = 0
  · change |c y * payoff d b r z (r.tree.retimeClocks (σ y)) .clipError -
      c y * (∫ v, U v.2 * B v ∂μ)| ≤ |c y| * _ * _
    simp [hy]
  let X (v : MarkedSample d.D.N × Record d.D.N) :=
    centeredDrawOverlap d.D y (offSpins v.2.1)
  have hPay : payoff d b r z (r.tree.retimeClocks (σ y)) .clipError =
      ∫ v, U v.2 * X v ∂recLaw d (σ y) A S := by
    have htop := assign_terminal d b h r u z y hr' hv 1 (Or.inr rfl)
    have hshare : ¬(r.tree.retimeClocks (σ y)).shareLeaf (mName false) (mName true) := by
      rw [CompactTree.retime_shareLeaf]
      exact hlive.1
    have hlevel : (r.tree.retimeClocks (σ y)).sharedLevel (mName false) (mName true) = y := by
      rw [CompactTree.retime_sharedLevel _ htop]
      exact hsplit y
    exact (shift_payoff_read d hd b z r hro _ O.stem O.terminal y hO (hO ▸ hn) (hO ▸ hnc)
      hAa (hOrdered y hy) (fun x hx => by
        rw [← hO]
        simp only [kept,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hl
        · exact hR
        · exact hm false
        · exact hm true) hshare hlevel (h₀ y) (h₁ y) hO₀ hO₁).trans
      (hRet y hy _ (hmU.mul (offSpin_meas d y))).symm
  have hTau : (∫ v, (X v-B v)^2 ∂recLaw d (σ y) A S) = physicalThermalSquare d.D y := by
    have hx := recorded_off_square d (σ y) S (K.retimeClocks (σ y)) A (P.retimeClocks (σ y))
      a haA (by simpa only [CompactForest.retime_labels] using haP) (split r)
      (hS ▸ hn) (hS ▸ hOrdered y hy)
      (by rw [← hS,hK,Heat.Spine.retime_plug]; rfl)
      (fun e => by simpa only [CompactForest.retime_labels] using hmp e)
      (sep_retime _ _ _ _ hsep)
    rw [hsplit y] at hx
    exact hx
  have hSame : (∫ v, U v.2 * B v ∂recLaw d (σ y) A S) = ∫ v, U v.2 * B v ∂μ := by
    have hs (t : Level) (ht : t ≠ split r) : σ y t = σ y₀ t := by
      rw [show σ y = Function.update (σ 0) (split r) y from clean_assign d b h r u z hr' hv y,
        show σ y₀ = Function.update (σ 0) (split r) y₀ from clean_assign d b h r u z hr' hv y₀,
        Function.update_of_ne ht, Function.update_of_ne ht]
    exact frozen_integral d _ _ S A (split r) hs hSafe b z hdep
      (fun v => v.2 * centeredSelf d.D y (standardSKMarkedCompression v.1))
      (measurable_snd.mul ((centered_meas d y).comp (measurable_standardSKMarkedCompression.comp measurable_fst)))
  have hPrice := priced_difference (recLaw d (σ y) A S) (fun v => U v.2) X B
    (loss d b z) C 2 he (hmU.comp measurable_snd) ((offSpin_meas d y).comp measurable_snd) hB
    (fun _ => hU _) (fun _ => centeredDrawOverlap_bound _ _ _) hbB (hSq y hy)
  rw [hTau,hSame] at hPrice
  change |c y * payoff d b r z (r.tree.retimeClocks (σ y)) .clipError -
    c y * (∫ v, U v.2 * B v ∂μ)| ≤ |c y| * _ * _
  rw [hPay, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hPrice (abs_nonneg _)

public theorem SpineClipTrack : SKSharp.Long.Spine.ClipTrackStatement := by
  intro _ _ d hd hclip b h hh r hr hro z hz
  exact .of_forall fun u => panel_track d hd hclip b h hh r hr hro z hz u

end
end SKSharp.Long.Proofs
