module
public import SX.Long.Statements.SpineRoutes
public import PlacementProduct
public import PlacementWindow
public import PlacementMultiplicity
public import HeatCubicAssignment

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper
open scoped Classical ENNReal

private theorem initial_forks :
    SKSharp.Long.Spine.initial.forkNodes =
      {SKSharp.Long.Spine.stamp 0, SKSharp.Long.Spine.stamp 1} := by
  simp [SKSharp.Long.Spine.initial, SKSharp.jointTree, SKSharp.jointPast,
    SKSharp.Heat.Placement.combTree, SKSharp.Heat.Placement.comb,
    SKSharp.Heat.Spine.pairChart, SKSharp.Heat.Spine.plug,
    SKSharp.Heat.CompactTree.forkNodes,
    SKSharp.Heat.CompactTree.forestForkNodes,
    SKSharp.Heat.CompactForest.append, SKSharp.Heat.CompactTree.twig,
    SKSharp.Scalar.scalarPairTree]

private theorem initial_labels_explicit :
    SKSharp.Long.Spine.initial.labels =
      Sum.inl (none, false) ::ₘ
        (Multiset.ofList ([Sum.inl (some (0 : Fin 1), false),
          Sum.inl (some (0 : Fin 1), true)] :
            List (SKSharp.Heat.MarkedNames.Name SKSharp.Long.Spine.O)) +
          {Sum.inl (none, true)}) := by
  unfold SKSharp.Long.Spine.initial SKSharp.jointTree
  rw [SKSharp.Heat.Placement.comb_labels]
  simp [SKSharp.jointPast]

private theorem initial_labels_nodup : SKSharp.Long.Spine.initial.labels.Nodup := by
  rw [initial_labels_explicit]
  decide

private theorem routes_unused :
    SKSharp.Heat.Placement.Unused 0 SKSharp.Long.Spine.initial
      SKSharp.Long.Spine.insertions := by
  constructor
  · simp [SKSharp.Long.Spine.insertions, SKSharp.Long.Spine.stamp]
  · intro z hz
    simp only [SKSharp.Long.Spine.insertions, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with hz | hz | hz | hz <;> subst z
    all_goals
      rw [initial_forks]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · intro h
        have hv := congrArg Subtype.val h
        norm_num [SKSharp.Long.Spine.stamp] at hv
      · constructor
        · intro h
          have hv := congrArg Subtype.val h
          norm_num [SKSharp.Long.Spine.stamp] at hv
        · intro h
          have hv := congrArg Subtype.val h
          norm_num [SKSharp.Long.Spine.stamp] at hv

private theorem route_labels_nodup (r : SKSharp.Long.Spine.Rte)
    (hr : r ∈ SKSharp.Heat.Placement.routes 0 SKSharp.Long.Spine.insertions
      SKSharp.Long.Spine.initial) : r.tree.labels.Nodup := by
  rw [SKSharp.Heat.Placement.route_names hr]
  rw [initial_labels_explicit]
  simp [SKSharp.Long.Spine.insertions, SKSharp.Heat.MarkedNames.mark,
    Multiset.nodup_add]

private theorem live_split_ne_current (r : SKSharp.Long.Spine.Rte)
    (hlive : SKSharp.Long.Spine.live r) :
    SKSharp.Long.Spine.split r ≠ SKSharp.Long.Spine.stamp 1 := by
  intro hs
  have hprod := hlive.2
  simp [SKSharp.Heat.Sites.mixedSplitGates, SKSharp.Heat.clockGateProduct,
    SKSharp.Heat.clockGateFactor, hlive.1] at hprod
  have hs' : r.tree.sharedLevel (SKSharp.Heat.MarkedNames.mark 0 false)
      (SKSharp.Heat.MarkedNames.mark 0 true) = SKSharp.Long.Spine.stamp 1 := by
    simpa [SKSharp.Long.Spine.split] using hs
  simp [SKSharp.Heat.hardClockGate, hs'] at hprod

private theorem split_classify (r : SKSharp.Long.Spine.Rte)
    (hr : r ∈ SKSharp.Long.Spine.panels) :
    (SKSharp.Long.Spine.old r ∧ SKSharp.Long.Spine.split r ∉ r.freeSlots) ∨
    (SKSharp.Long.Spine.split r ∈ r.freeSlots ∧ ¬SKSharp.Long.Spine.old r ∧
      SKSharp.Long.Spine.split r ≠ SKSharp.Long.Spine.stamp 1) := by
  rcases List.mem_filter.mp hr with ⟨hroutes, hdec⟩
  have hlive : SKSharp.Long.Spine.live r := of_decide_eq_true hdec
  have hnd := route_labels_nodup r hroutes
  have hx : SKSharp.Heat.MarkedNames.mark 0 false ∈ r.tree.labels := by
    rw [SKSharp.Heat.Placement.route_names hroutes]
    simp [SKSharp.Long.Spine.insertions]
  have hy : SKSharp.Heat.MarkedNames.mark 0 true ∈ r.tree.labels := by
    rw [SKSharp.Heat.Placement.route_names hroutes]
    simp [SKSharp.Long.Spine.insertions]
  have hsplit : SKSharp.Long.Spine.split r ∈ r.tree.forkNodes := by
    exact SKSharp.Heat.CompactTree.sharedLevel_mem hnd hx hy hlive.1
  have hloc := (SKSharp.Heat.Placement.route_has_slot hroutes
    (SKSharp.Long.Spine.split r)).mp hsplit
  have hne := live_split_ne_current r hlive
  have hdisj (q : SKSharp.Heat.ClockLevel) (hq : q ∈ r.freeSlots) :
      q ∉ insert 0 SKSharp.Long.Spine.initial.forkNodes :=
    SKSharp.Heat.Placement.freeSlots_disjoint routes_unused hroutes hq
  rcases hloc with hfree | hold
  · right
    refine ⟨hfree, ?_, hne⟩
    intro hold
    exact hdisj _ (hold ▸ hfree) (by simp [initial_forks, SKSharp.Long.Spine.stamp])
  · rw [initial_forks] at hold
    simp only [Finset.mem_insert, Finset.mem_singleton] at hold
    rcases hold with hold | hold
    · left
      refine ⟨hold, ?_⟩
      intro hfree
      exact hdisj _ hfree (by simp [hold, initial_forks, SKSharp.Long.Spine.stamp])
    · exact False.elim (hne hold)

open SKSharp.Heat SKSharp.Heat.Placement in
private noncomputable def extS (S : Finset ClockLevel) (u : ↥S → ClockLevel) (σ : Times) : Times :=
  fun x => if hx : x ∈ S then u ⟨x, hx⟩ else σ x

open SKSharp.Heat SKSharp.Heat.Placement in
private theorem extS_meas (S : Finset ClockLevel) (σ : Times) :
    Measurable (fun u : ↥S → ClockLevel => extS S u σ) := by
  refine measurable_pi_iff.mpr (fun x => ?_)
  by_cases hx : x ∈ S
  · simp only [extS, hx, ↓reduceDIte]; exact measurable_pi_apply _
  · simp only [extS, hx, ↓reduceDIte]; exact measurable_const

open SKSharp.Heat SKSharp.Heat.Placement in
private theorem extS_int {ν : Measure ClockLevel} [IsFiniteMeasure ν] (S : Finset ClockLevel)
    {Φ : Times → ℝ} (hΦ : Regular Φ) (σ : Times) :
    Integrable (fun u => Φ (extS S u σ)) (Measure.pi fun _ : ↥S => ν) := by
  obtain ⟨C, _, hb⟩ := hΦ.bound
  exact (integrable_const C).mono' (hΦ.meas.comp (extS_meas S σ)).aestronglyMeasurable
    (.of_forall fun _ => hb _)

open SKSharp.Heat SKSharp.Heat.Placement in
private theorem extS_union (a : ClockLevel) (S : Finset ClockLevel) (ha : a ∉ S)
    (hd : Disjoint ({a} : Finset ClockLevel) S) (r : ClockLevel) (u : ↥S → ClockLevel)
    (σ : Times) :
    extS ({a} ∪ S) (MeasurableEquiv.piFinsetUnion (fun _ : ClockLevel => ClockLevel) hd
      ((MeasurableEquiv.funUnique ↥({a} : Finset ClockLevel) ClockLevel).symm r, u)) σ =
      extS S u (Function.update σ a r) := by
  funext x
  by_cases hxa : x = a
  · subst hxa
    have h1 : x ∈ ({x} ∪ S : Finset ClockLevel) := by simp
    simp only [extS, h1, ha, ↓reduceDIte, Function.update_self]
    exact (Equiv.piFinsetUnion_left (fun _ : ClockLevel => ClockLevel) hd
      (Finset.mem_singleton_self x) h1).trans rfl
  · by_cases hxS : x ∈ S
    · have h1 : x ∈ ({a} ∪ S : Finset ClockLevel) := by simp [hxS]
      simp only [extS, h1, hxS, ↓reduceDIte]
      exact Equiv.piFinsetUnion_right (fun _ : ClockLevel => ClockLevel) hd hxS h1
    · have h1 : x ∉ ({a} ∪ S : Finset ClockLevel) := by simp [hxS, hxa]
      simp only [extS, h1, hxS, ↓reduceDIte, Function.update_of_ne hxa]

open SKSharp.Heat SKSharp.Heat.Placement in
private theorem key {ν : Measure ClockLevel} [IsFiniteMeasure ν] :
    ∀ (M : List ClockLevel), M.Nodup → ∀ (S : Finset ClockLevel), S = M.toFinset →
    ∀ (Φ : Times → ℝ), Regular Φ → ∀ σ : Times,
      integrateSlots ν Φ M σ = ∫ u, Φ (extS S u σ) ∂(Measure.pi fun _ : ↥S => ν)
  | [], _, S, hS, Φ, _, σ => by
    subst hS
    have : IsEmpty ↥(([] : List ClockLevel).toFinset) := ⟨fun x => by simpa using x.2⟩
    rw [Measure.pi_of_empty, integral_dirac]
    have : ∀ u : ↥(([] : List ClockLevel).toFinset) → ClockLevel, extS _ u σ = σ := by
      intro u; funext x; simp [extS]
    rw [this]; rfl
  | a :: M, hnd, S, hS, Φ, hΦ, σ => by
    have ha : a ∉ M := (List.nodup_cons.mp hnd).1
    have hM := (List.nodup_cons.mp hnd).2
    have hS' : S = {a} ∪ M.toFinset := by rw [hS, List.toFinset_cons, Finset.insert_eq]
    subst hS'
    have haS : a ∉ M.toFinset := by simpa using ha
    have hd : Disjoint ({a} : Finset ClockLevel) M.toFinset := by simpa using haS
    have mp := measurePreserving_piFinsetUnion hd (fun _ : ClockLevel => ν)
    rw [← mp.integral_comp' (fun u => Φ (extS _ u σ))]
    have hint : Integrable (fun p => Φ (extS ({a} ∪ M.toFinset)
        (MeasurableEquiv.piFinsetUnion (fun _ : ClockLevel => ClockLevel) hd p) σ))
        ((Measure.pi fun _ : ↥({a} : Finset ClockLevel) => ν).prod
          (Measure.pi fun _ : ↥M.toFinset => ν)) := by
      exact (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
        (extS_int _ hΦ σ)
    rw [integral_prod _ hint]
    have mu := (measurePreserving_funUnique ν ↥({a} : Finset ClockLevel)).symm
    refine Eq.trans ?_ (mu.integral_comp' (fun v => ∫ y, Φ (extS ({a} ∪ M.toFinset)
      (MeasurableEquiv.piFinsetUnion (fun _ : ClockLevel => ClockLevel) hd (v, y)) σ)
        ∂(Measure.pi fun _ : ↥M.toFinset => ν)))
    simp only [integrateSlots]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [extS_union a _ haS hd]
    exact key M hM _ rfl Φ hΦ _

private theorem stamp_ne_01 : SKSharp.Long.Spine.stamp 1 ≠ SKSharp.Long.Spine.stamp 0 := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [SKSharp.Long.Spine.stamp] at hv

open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Long.Spine in
private theorem place_0 (q t : ClockLevel) : place q t (stamp 0) = q := by
  simp [place]

open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Long.Spine in
private theorem place_1 (q t : ClockLevel) : place q t (stamp 1) = t := by
  simp [place, stamp_ne_01]

open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Long.Spine in
private theorem place_x (q t x : ClockLevel) (h0 : x ≠ stamp 0) (h1 : x ≠ stamp 1) :
    place q t x = x := by
  simp [place, h0, h1]

open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Long.Spine in
private theorem assign_eq (d : SKSharp.Long.Row) (b : Mode) (h : ℝ) (r : Rte)
    (z : SKSharp.LongList) (u : Slots r) (y : ClockLevel) :
    assign d b h r u z y = fun x =>
      if x = stamp 0 then z.2 else if x = stamp 1 then clockAt d b h z
      else if x = split r then y else extS (outerSlots r) u (place z.2 (clockAt d b h z)) x := by
  funext x
  simp only [assign, extS]
  by_cases hx0 : x = stamp 0
  · simp [hx0]
  by_cases hx1 : x = stamp 1
  · simp [hx1]
  simp only [hx0, hx1, ↓reduceIte]
  by_cases hxs : x = split r
  · simp [hxs]
  simp only [hxs, ↓reduceIte]
  by_cases hxS : x ∈ outerSlots r
  · simp [hxS]
  · simp [hxS, place_x _ _ x hx0 hx1]

open SKSharp.Heat.Placement (routes freeSlots_unique freeSlots_disjoint integrateSlots
  integrateSlots_perm integrateSlots_append Regular) in
open SKSharp.Long.Spine in
public theorem SpineProduct : SKSharp.Long.Spine.ProductStatement := by
  intro d b h z r hr F hF
  dsimp only
  have hfin : IsFiniteMeasure (freeMeasure d.D) := by unfold freeMeasure; infer_instance
  have hroutes : r ∈ routes 0 insertions SKSharp.Long.Spine.initial :=
    (List.mem_filter.mp hr).1
  have hnd : r.freeSlots.Nodup := freeSlots_unique routes_unused hroutes
  have hL0 : stamp 0 ∉ r.freeSlots := fun hq =>
    freeSlots_disjoint routes_unused hroutes hq (by simp [initial_forks])
  have hL1 : stamp 1 ∉ r.freeSlots := fun hq =>
    freeSlots_disjoint routes_unused hroutes hq (by simp [initial_forks])
  have hO0 : stamp 0 ∉ outerSlots r := by
    simp only [outerSlots, Finset.mem_erase, List.mem_toFinset, not_and]
    exact fun _ => hL0
  have hO1 : stamp 1 ∉ outerSlots r := by
    simp only [outerSlots, Finset.mem_erase, List.mem_toFinset, not_and]
    exact fun _ => hL1
  have hA := fun u y => assign_eq d b h r z u y
  rcases split_classify r hr with ⟨hold, hs⟩ | ⟨hs, hnold, hs1⟩
  ·
    have hS : outerSlots r = r.freeSlots.toFinset := by
      unfold outerSlots
      exact Finset.erase_eq_of_notMem (by simpa [List.mem_toFinset] using hs)
    have hB : ∀ u y, assign d b h r u z y =
        extS (outerSlots r) u (place z.2 (clockAt d b h z)) := by
      intro u y
      rw [hA u y]
      funext x
      by_cases hx0 : x = stamp 0
      · subst hx0
        simp only [↓reduceIte, extS, hO0, ↓reduceDIte, place_0]
      by_cases hx1 : x = stamp 1
      · subst hx1
        simp only [stamp_ne_01, ↓reduceIte, extS, hO1, ↓reduceDIte, place_1]
      have hxs : x ≠ split r := by rw [hold]; exact hx0
      simp only [hx0, hx1, hxs, ↓reduceIte]
    simp only [hold, ↓reduceIte, hB]
    refine ⟨fun u => integrable_const _, ?_, ?_⟩
    · unfold auxLaw; exact extS_int _ hF _
    · unfold auxLaw; exact key _ hnd _ hS F hF _
  ·
    have hS : outerSlots r = (r.freeSlots.erase (split r)).toFinset := by
      unfold outerSlots
      ext x
      simp [List.mem_toFinset, hnd.mem_erase_iff]
    have h0s : stamp 0 ≠ split r := fun e => hnold e.symm
    have h1s : stamp 1 ≠ split r := fun e => hs1 e.symm
    have hB : ∀ u y, assign d b h r u z y =
        Function.update (extS (outerSlots r) u (place z.2 (clockAt d b h z))) (split r) y := by
      intro u y
      rw [hA u y]
      funext x
      by_cases hx0 : x = stamp 0
      · subst hx0
        rw [Function.update_of_ne h0s]
        simp only [↓reduceIte, extS, hO0, ↓reduceDIte, place_0]
      by_cases hx1 : x = stamp 1
      · subst hx1
        rw [Function.update_of_ne h1s]
        simp only [stamp_ne_01, ↓reduceIte, extS, hO1, ↓reduceDIte, place_1]
      by_cases hxs : x = split r
      · subst hxs
        simp only [hx0, hx1, ↓reduceIte, Function.update_self]
      rw [Function.update_of_ne hxs]
      simp only [hx0, hx1, hxs, ↓reduceIte]
    have hnold' : ¬ old r := hnold
    simp only [hnold', ↓reduceIte, hB]
    let Φ := integrateSlots (freeMeasure d.D) F [split r]
    have hΦ : Regular Φ := hF.integrateSlots _ _
    have hf : ∀ u : Slots r, (∫ y, F (Function.update
        (extS (outerSlots r) u (place z.2 (clockAt d b h z))) (split r) y) ∂freeMeasure d.D) =
        Φ (extS (outerSlots r) u (place z.2 (clockAt d b h z))) := fun u => rfl
    simp only [hf]
    refine ⟨fun u => hF.integrable _ _, ?_, ?_⟩
    · unfold auxLaw; exact extS_int _ hΦ _
    · have hperm : r.freeSlots.Perm (r.freeSlots.erase (split r) ++ [split r]) :=
        (List.perm_cons_erase hs).trans (List.perm_append_singleton _ _).symm
      rw [integrateSlots_perm hF hperm hnd, integrateSlots_append]
      unfold auxLaw
      exact key _ (hnd.erase _) _ hS Φ hΦ _

end SKSharp.Long.Proofs
