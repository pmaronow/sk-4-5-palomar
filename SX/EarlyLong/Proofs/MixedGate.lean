module
public import SX.EarlyLong.Statements.Mixed
import SitesCombTerms
import PlacementSlotsOrder
import UNearMaskReceipts

namespace SKSharp.EarlyLong.Proofs

open SKSharp.EL SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement
open SKSharp.Heat.MarkedNames SKSharp.Heat.CompactTree SKSharp.Heat.CompactRow
open SKSharp.Scalar
open SKUpper MeasureTheory Set
open scoped Classical BigOperators
noncomputable section

private def mixPivot : Level := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩

private def mixStampList : List Level :=
  [⟨(1 : ℝ) / 5, by norm_num, by norm_num⟩,
   ⟨(2 : ℝ) / 5, by norm_num, by norm_num⟩,
   ⟨(3 : ℝ) / 5, by norm_num, by norm_num⟩,
   ⟨(4 : ℝ) / 5, by norm_num, by norm_num⟩]

private def mixedSlots (i j : ℕ) : List (MName × Level) :=
  (Cavity.tags marks ({i, j} : Cavity.Labels)).zip mixStampList

private theorem pair_card (i j : ℕ) (hij : i ≠ j) : ({i, j} : Cavity.Labels).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simp [hij]), Finset.card_singleton]

private theorem mixedTags_length (i j : ℕ) (hij : i ≠ j) :
    (Cavity.tags (marks (O := JointName 0)) ({i, j} : Cavity.Labels)).length = 4 := by
  rw [tags_card, pair_card i j hij]

private theorem mixedSlots_fst (i j : ℕ) (hij : i ≠ j) :
    (mixedSlots i j).map Prod.fst =
      Cavity.tags (marks (O := JointName 0)) ({i, j} : Cavity.Labels) :=
  List.map_fst_zip (mixedTags_length i j hij).le

private theorem mixedSlots_snd (i j : ℕ) (hij : i ≠ j) :
    (mixedSlots i j).map Prod.snd = mixStampList :=
  List.map_snd_zip (mixedTags_length i j hij).ge

private theorem level_ne_of_val_ne {x y : Level} (h : (x : ℝ) ≠ (y : ℝ)) : x ≠ y := by
  intro he
  exact h (congrArg Subtype.val he)

private theorem stamp_mem_props {x : Level} (hx : x ∈ mixStampList) :
    x ≠ 0 ∧ x ≠ mixPivot ∧ x ≠ 1 := by
  simp only [mixStampList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h <;> subst x <;>
    exact ⟨level_ne_of_val_ne (by norm_num),
      level_ne_of_val_ne (by norm_num [mixPivot]),
      level_ne_of_val_ne (by norm_num)⟩

private theorem mixPivot_ne_zero : mixPivot ≠ 0 :=
  level_ne_of_val_ne (by norm_num [mixPivot])

private theorem mixPivot_ne_one : mixPivot ≠ 1 :=
  level_ne_of_val_ne (by norm_num [mixPivot])

private theorem mixed_base_forks (z : Level) :
    z ∈ (historyTree mLeft mRight mixPivot []).forkNodes ↔ z = mixPivot := by
  simpa only [List.map_nil, List.not_mem_nil, false_or] using
    (comb_forks (x := (Sum.inl mLeft : MName)) (y := Sum.inl mRight)
      (b := []) (p := mixPivot) z)

private theorem mixCombPanel (i j : ℕ) (hij : i ≠ j) :
    CombPanel mLeft mRight mixPivot 0 [] (mixedSlots i j) {i, j} := by
  have hfst := mixedSlots_fst i j hij
  have hsnd := mixedSlots_snd i j hij
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hfst, ?_⟩
  · rw [comb_labels]
    apply (Multiset.Nodup.ext (by simp [mLeft, mRight])
      (Heat.MarkedNames.active (O := JointName 0) ∅).nodup).2
    intro z
    have hu : (Finset.univ : Finset (JointName 0)) = {mLeft, mRight} := by
      ext z
      rcases z with ⟨o, b⟩
      cases o with
      | none => cases b <;> simp [mLeft, mRight]
      | some k => exact Fin.elim0 k
    simp [Heat.MarkedNames.active, hu, mLeft, mRight]
  · simp
  · exact fun h => mixPivot_ne_zero ((mixed_base_forks 0).mp h).symm
  · norm_num [mixPivot]
  · exact fun h => mixPivot_ne_one ((mixed_base_forks 1).mp h).symm
  · refine ⟨?_, ?_⟩
    · rw [hsnd]
      norm_num [mixStampList]
    · intro z hz
      have hz' : z.2 ∈ mixStampList := by
        rw [← hsnd]
        exact List.mem_map_of_mem hz
      obtain ⟨hz0, hzp, _⟩ := stamp_mem_props hz'
      exact ⟨hz0, fun hFork => hzp ((mixed_base_forks z.2).mp hFork)⟩
  · intro z hz
    have hz' : z.2 ∈ mixStampList := by
      rw [← hsnd]
      exact List.mem_map_of_mem hz
    exact (stamp_mem_props hz').2.2

private def mixedRoutes (i j : ℕ) : List (Route MName) :=
  routes 0 (mixedSlots i j) (historyTree mLeft mRight mixPivot [])

private abbrev mixedBirth (i : ℕ) (R : Route MName) : Level :=
  R.tree.sharedLevel (mark i false) (mark i true)

private def mixedRouteGood (i j : ℕ) (R : Route MName) : Prop :=
  mixedBirth i R ∈ R.freeSlots ∧ ¬R.tree.shareLeaf (mark i false) (mark i true) ∧
    R.pairSlot (mark j false) (mark j true) mixPivot

private theorem mixed_free_away {i j : ℕ} (hij : i ≠ j) {R : Route MName}
    (hR : R ∈ mixedRoutes i j) {z : Level} (hz : z ∈ R.freeSlots) :
    z ∉ ({0, mixPivot, 1} : Finset Level) := by
  have H := mixCombPanel i j hij
  have h := freeSlots_disjoint H.fresh hR hz
  have hp : mixPivot ∈ (historyTree mLeft mRight mixPivot []).forkNodes := history_pivot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨fun e => h (e ▸ Finset.mem_insert_self ..), ?_, fun e => H.route_top hR (e ▸ hz)⟩
  intro e
  subst z
  exact h (Finset.mem_insert_of_mem hp)

private def routeToMix (i j : ℕ) (hij : i ≠ j) (R : Route MName)
    (hR : R ∈ mixedRoutes i j) (hg : mixedRouteGood i j R) : MixRoute where
  i := i
  j := j
  diff := hij
  pivot := mixPivot
  slots := mixedSlots i j
  template := mixCombPanel i j hij
  path := R
  valid := hR
  birth := mixedBirth i R
  fresh := ⟨hg.2.1, rfl⟩
  current := hg.2.2
  different := fun e => mixed_free_away hij hR hg.1 (by simp [e])

private theorem mix_tree_base (p : Level) :
    jointTree (emptyTimes p) = historyTree mLeft mRight p [] := by
  simp [jointTree, emptyTimes, jointPast]

private theorem mix_retime (σ : Times) :
    (historyTree mLeft mRight mixPivot []).retimeClocks σ =
      jointTree (emptyTimes (σ mixPivot)) := by
  simp only [mix_tree_base, historyTree, comb_empty, scalarPairTree, CompactTree.retimeClocks,
    CompactForest.retimeClocks, CompactTree.retimeTwig]

private theorem mix_base_retime (p : Level) :
    (historyTree mLeft mRight mixPivot []).retimeClocks (Function.update id mixPivot p) =
      jointTree (emptyTimes p) := by
  simpa only [Function.update_self] using mix_retime (Function.update id mixPivot p)

private theorem mix_base_strict (σ : Times) (hp : (0 : Level) < σ mixPivot) :
    StrictAt 0 ((historyTree mLeft mRight mixPivot []).retimeClocks σ) := by
  rw [mix_retime, mix_tree_base, comb_order]
  simpa using hp

private theorem mix_assigned (p : Level) (hp : p ∈ physicalInterior) :
    Assigned mLeft mRight mixPivot 0 [] (Function.update id mixPivot p) := by
  refine ⟨Function.update_of_ne mixPivot_ne_zero.symm p id,
    Function.update_of_ne mixPivot_ne_one.symm p id, ?_, mix_base_strict _ ?_⟩
  · rw [Function.update_self]
    exact hp.2
  · rw [Function.update_self]
    exact hp.1

private def mixedGateList (fresh current : ℕ) : List (ClockGate MName) :=
  [pairClockGate fresh false, pairClockGate current true]

private def mixedTest (s : Site) (fresh current : ℕ) : CompactTree MName → ℝ :=
  pairTest s.D s.time.1 s.Q mLeft mRight (fun _ => 1) fresh current

private def mixedPanelSumTerm (s : Site) (fresh current : ℕ) (R : Route MName)
    (σ : Times) : ℝ :=
  clockGateProduct (hardClockGate mixPivot) (mixedGateList fresh current) R.tree *
    pairRoute s.D s.time.1 s.Q mLeft mRight (fun _ => 1) fresh current R σ

private theorem mixed_gate_tags (s : Site) (fresh current : ℕ) (hfc : fresh ≠ current)
    (p : Level) (hp : p ∈ physicalInterior) :
    gatedProductRun s.D s.time.1 s.Q (fun _ => 1) (pair mLeft mRight)
      ({fresh, current} : Cavity.Labels) p (mixedGateList fresh current)
      (jointTree (emptyTimes p)) (Cavity.tags marks {fresh, current}) =
    ((mixedRoutes fresh current).map
      fun R => mixedPanelSumTerm s fresh current R (Function.update id mixPivot p)).sum := by
  let base := historyTree mLeft mRight mixPivot []
  let slots := mixedSlots fresh current
  let A : Cavity.Labels := {fresh, current}
  let σ : Times := Function.update id mixPivot p
  let gates := mixedGateList fresh current
  let w := CompactWeights.ofFree s.D.s (freeMeasure s.D)
  let f := mixedTest s fresh current
  have hν : ∀ q, freeMeasure s.D {q} = 0 :=
    SKSharp.actualFree_atomless s.clock s.transport
  have : IsFiniteMeasure (freeMeasure s.D) := by
    unfold freeMeasure
    infer_instance
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure s.D))
  have H := mixCombPanel fresh current hfc
  have hσ : Assigned mLeft mRight mixPivot 0 [] σ := mix_assigned p hp
  have hσp : σ mixPivot = p := Function.update_self mixPivot p id
  have hF : TreeTestMeasurable (fun _ : Unit => f) :=
    pairTest_meas s.D s.time.1 s.Q mLeft mRight
      (g := fun _ : Unit => fun _ => (1 : ℝ)) (fun _ => measurable_const) fresh current
  have hFbound : ∀ V, ‖f V‖ ≤ cumulantBound A * (1 * 2 ^ A.card) :=
    pairTest_bound s.D s.time.1 s.Q mLeft mRight
      (G := fun _ => (1 : ℝ)) (by norm_num) (fun _ => by norm_num) fresh current
  have hC : 0 ≤ cumulantBound A * (1 * 2 ^ A.card) := by
    unfold cumulantBound
    positivity
  have hStamped := run_eq_stamped w hν
    (CompactWeights.ofFree_bounded s.D.s (freeMeasure s.D))
    (CompactWeights.ofFree_left_measurable s.D.s (freeMeasure s.D))
    (CompactWeights.ofFree_right_measurable s.D.s (freeMeasure s.D))
    0 slots base H.fresh σ hσ.top mixPivot history_pivot H.fresh_top hσ.unique gates f hF
    (cumulantBound A * (1 * 2 ^ A.card)) hC hFbound
  rw [hσ.start, hσp, H.tags_eq] at hStamped
  rw [← mix_base_retime p]
  unfold gatedProductRun
  refine Eq.trans ?_ hStamped
  apply Sites.run_congr (keep := fun _ => False) w (fun _ _ => id) 0
    (base.retimeClocks σ) hσ.strict.2
  intro W hW _ _
  simp only [f, mixedTest, pairTest, endpointCubicTest]
  rw [endpointProductMoment_ordered s.D s.time.1 id (fun _ => 1) {fresh, current} W hW]
  simp only [productMoment, id_eq, gates]

private theorem mixed_gate_routes (s : Site) (fresh current : ℕ) (hfc : fresh ≠ current)
    (p : Level) (hp : p ∈ physicalInterior) :
    gatedProductRun s.D s.time.1 s.Q (fun _ => 1) (pair mLeft mRight)
      ({fresh, current} : Cavity.Labels) p (mixedGateList fresh current)
      (jointTree (emptyTimes p)) (marks fresh ++ marks current) =
    ((mixedRoutes fresh current).map
      fun R => mixedPanelSumTerm s fresh current R (Function.update id mixPivot p)).sum := by
  have hν : ∀ q, freeMeasure s.D {q} = 0 :=
    SKSharp.actualFree_atomless s.clock s.transport
  have hOrdered : (jointTree (emptyTimes p)).orderedForks := by
    rw [← mix_base_retime p]
    exact (mix_assigned p hp).strict.2
  have hLabels : (jointTree (emptyTimes p)).labels = (active (O := JointName 0) ∅).val := by
    rw [← mix_base_retime p, CompactTree.retime_labels]
    exact (mixCombPanel fresh current hfc).names
  have hPermRun := gatedProductRun_perm (C := 1) s.D s.hm s.size s.time
    (WeakClock.of_upper s.clock) hν (fun _ => (1 : ℝ)) (by norm_num)
    (fun _ => by norm_num) (pair mLeft mRight) (fun z => (pair_abs _ _ z).le)
    {fresh, current} p hp.1 hp.2 (mixedGateList fresh current)
    (Sites.gates_pair_mem fresh current false true)
    (jointTree (emptyTimes p)) hOrdered hLabels rfl (Sites.tags_pair_perm fresh current hfc)
  exact hPermRun.symm.trans (mixed_gate_tags s fresh current hfc p hp)

private theorem mixed_birth_free {i j : ℕ} (hij : i ≠ j) {R : Route MName}
    (hR : R ∈ mixedRoutes i j) (hi : ¬R.tree.shareLeaf (mark i false) (mark i true)) :
    mixedBirth i R ∈ R.freeSlots ↔ mixedBirth i R ≠ mixPivot := by
  refine ⟨fun h e => mixed_free_away hij hR h (by simp [e]), ?_⟩
  intro h
  have hn := (mixCombPanel i j hij).route_labels hR
  have hm (b : Bool) : mark i b ∈ R.tree.labels := by
    rw [hn]
    exact (active_mark (O := JointName 0) {i, j} i b).mpr (Finset.mem_insert_self i {j})
  have hz := sharedLevel_mem (hn.symm ▸ (active (O := JointName 0) {i, j}).nodup)
    (hm false) (hm true) hi
  rcases (route_has_slot hR _).mp hz with hz | hz
  · exact hz
  · exact False.elim (h ((mixed_base_forks _).mp hz))

private theorem mixed_stamp_term (s : Site) {i j : ℕ} (hij : i ≠ j) (R : Route MName)
    (hR : R ∈ mixedRoutes i j) (σ : Times) :
    mixedPanelSumTerm s i j R σ =
      if mixedRouteGood i j R then
        pairRoute s.D s.time.1 s.Q mLeft mRight (fun _ => 1) i j R σ
      else 0 := by
  let w := CompactWeights.ofFree s.D.s (freeMeasure s.D)
  by_cases hi : R.tree.shareLeaf (mark i false) (mark i true)
  · have hz : pairRoute s.D s.time.1 s.Q mLeft mRight (fun _ => 1) i j R σ = 0 :=
      pair_panel_share (i := i) (j := j) s.D s.time.1 s.Q w
        (Finset.mem_insert_self _ _) hi σ
    simp only [mixedPanelSumTerm, hz, mul_zero, ite_self]
  by_cases hj : R.tree.shareLeaf (mark j false) (mark j true)
  · have hz : pairRoute s.D s.time.1 s.Q mLeft mRight (fun _ => 1) i j R σ = 0 :=
      pair_panel_share (i := i) (j := j) s.D s.time.1 s.Q w
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hj σ
    simp only [mixedPanelSumTerm, hz, mul_zero, ite_self]
  have hGood : mixedRouteGood i j R ↔
      mixedBirth i R ≠ mixPivot ∧ R.tree.sharedLevel (mark j false) (mark j true) = mixPivot := by
    simp [mixedRouteGood, Route.pairSlot, hi, hj, mixed_birth_free hij hR hi]
  by_cases he : mixedBirth i R = mixPivot <;>
    by_cases hf : R.tree.sharedLevel (mark j false) (mark j true) = mixPivot <;>
    simp [mixedPanelSumTerm, mixedGateList, clockGateProduct, clockGateFactor, pairClockGate,
      hardClockGate, hGood, hi, hj, he, hf]

private theorem mixed_route_value (s : Site) {i j : ℕ} (hij : i ≠ j)
    (R : Route MName) (hR : R ∈ mixedRoutes i j) (hg : mixedRouteGood i j R)
    (p : Level) (hp : p ∈ physicalInterior) :
    (routeToMix i j hij R hR hg).value s p =
      pairRoute s.D s.time.1 s.Q mLeft mRight (fun _ => 1) i j R
        (Function.update id mixPivot p) := by
  let I : Finset Level := {0, mixPivot, 1}
  let τ : Times := Function.update id mixPivot p
  let w := CompactWeights.ofFree s.D.s (freeMeasure s.D)
  let f := mixedTest s i j
  have hPanel : (routeToMix i j hij R hR hg).panel s p =
      fun σ => R.panel w f (patchTimes I σ τ) := by
    funext σ
    let κ := patchTimes I σ τ
    change _ = R.panel w f κ
    have h0 : κ 0 = 0 :=
      (patchTimes_of_mem I σ τ (by simp [I])).trans (mix_assigned p hp).start
    have hp' : κ mixPivot = p :=
      (patchTimes_of_mem I σ τ (by simp [I])).trans (Function.update_self mixPivot p id)
    have ho : StrictAt (κ 0) ((historyTree mLeft mRight mixPivot []).retimeClocks κ) := by
      rw [h0]
      exact mix_base_strict κ (hp' ▸ hp.1)
    rw [panel_eq w f hR κ ho, h0]
    simp only [MixRoute.panel, MixRoute.coeff, MixRoute.cell, MixRoute.phys, MixRoute.tree,
      MixRoute.assign, routeToMix, hp, true_and]
    change (if StrictAt 0 (R.tree.retimeClocks κ) then _ else 0) * _ = _
    by_cases h : StrictAt 0 (R.tree.retimeClocks κ)
    · simp only [ite_eq_left h, f, mixedTest, pairTest, endpointCubicTest, mul_assoc]
      rfl
    · simp only [ite_eq_right h, zero_mul]
  have hPatch : patchTimes I id τ = τ := by
    funext z
    by_cases hz : z ∈ I
    · exact patchTimes_of_mem I id τ hz
    · have hzp : z ≠ mixPivot := fun e => hz (by simp [I, e])
      rw [patchTimes_of_nmem I id τ hz]
      exact (Function.update_of_ne hzp p id).symm
  change integrateSlots (freeMeasure s.D) ((routeToMix i j hij R hR hg).panel s p)
    R.freeSlots id = integrateSlots (freeMeasure s.D) (R.panel w f) R.freeSlots τ
  rw [hPanel, integrateSlots_patch _ _ _ I (fun _ hz => mixed_free_away hij hR hz), hPatch]

private theorem mixed_value_outside (s : Site) (r : MixRoute) (p : Level)
    (hp : p ∉ physicalInterior) : r.value s p = 0 := by
  have h : r.panel s p = fun _ => 0 := by
    funext σ
    simp [MixRoute.panel, MixRoute.coeff, MixRoute.cell, hp]
  rw [MixRoute.value, h, integrateSlots_zero]

private def mixedRow (i j : ℕ) (hij : i ≠ j) (R : {R // R ∈ mixedRoutes i j}) :
    Option MixRoute :=
  if h : mixedRouteGood i j R.1 then some (routeToMix i j hij R.1 R.2 h) else none

private def mixedRows (i j : ℕ) (hij : i ≠ j) : List MixRoute :=
  (mixedRoutes i j).attach.filterMap (mixedRow i j hij)

private theorem mixed_rows_length (i j : ℕ) (hij : i ≠ j) :
    (mixedRows i j hij).length ≤ 22^4 := by
  have hs : (mixedSlots i j).length = 4 := by
    simpa only [List.length_map, mixedTags_length i j hij]
      using congrArg List.length (mixedSlots_fst i j hij)
  have hb : (historyTree mLeft mRight mixPivot []).size = 3 := by
    simp [historyTree, comb_size]
  have hc := route_count 0 (mixedSlots i j) (historyTree mLeft mRight mixPivot [])
  rw [hs, hb] at hc
  calc
    _ ≤ (mixedRoutes i j).attach.length := List.length_filterMap_le _ _
    _ = (mixedRoutes i j).length := List.length_attach
    _ ≤ 22^4 := hc

private theorem filterMap_sum {α β : Type} (l : List α) (f : α → Option β) (g : β → ℝ) :
    ((l.filterMap f).map g).sum = (l.map fun a => ((f a).map g).getD 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih]

private theorem mixed_rows_sum (s : Site) (i j : ℕ) (hij : i ≠ j) (p : Level)
    (hp : p ∈ physicalInterior) :
    ((mixedRows i j hij).map fun r => r.value s p).sum =
      ((mixedRoutes i j).map fun R =>
        mixedPanelSumTerm s i j R (Function.update id mixPivot p)).sum := by
  unfold mixedRows
  rw [filterMap_sum]
  calc
    _ = ((mixedRoutes i j).attach.map fun R =>
        mixedPanelSumTerm s i j R.1 (Function.update id mixPivot p)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro R _
      rw [mixed_stamp_term s hij R.1 R.2]
      by_cases h : mixedRouteGood i j R.1
      · simp only [mixedRow, dite_eq_left h, ite_eq_left h, Option.map_some, Option.getD_some,
          mixed_route_value s hij R.1 R.2 h p hp]
      · simp only [mixedRow, dite_eq_right h, ite_eq_right h, Option.map_none, Option.getD_none]
    _ = _ := congrArg List.sum (List.attach_map_val (l := mixedRoutes i j)
      (f := fun R => mixedPanelSumTerm s i j R (Function.update id mixPivot p)))

private theorem mixed_gate_false (s : Site) (i j : ℕ) (hij : i ≠ j) :
    ∃ rows : List MixRoute, rows.length ≤ 22^4 ∧
      ∀ p : Level, physicalInterior.indicator
        (fun q => combGateResponse s.D s.time.1 s.Q mLeft mRight (fun _ => 1)
          (jointTree (emptyTimes q)) q i j false true) p =
        (rows.map fun r => r.value s p).sum := by
  refine ⟨mixedRows i j hij, mixed_rows_length i j hij, fun p => ?_⟩
  by_cases hp : p ∈ physicalInterior
  · rw [Set.indicator_of_mem hp]
    exact (mixed_gate_routes s i j hij p hp).trans (mixed_rows_sum s i j hij p hp).symm
  · simp [mixed_value_outside, hp]

private theorem mixed_gate_commute (s : Site) (p : Level) (i j : ℕ) :
    combGateResponse s.D s.time.1 s.Q mLeft mRight (fun _ => 1)
      (jointTree (emptyTimes p)) p i j true false =
    combGateResponse s.D s.time.1 s.Q mLeft mRight (fun _ => 1)
      (jointTree (emptyTimes p)) p j i false true := by
  unfold combGateResponse
  rw [Finset.pair_comm i j]
  have h (T : CompactTree MName) :
      clockGateProduct (hardClockGate p) [pairClockGate i true, pairClockGate j false] T =
        clockGateProduct (hardClockGate p) [pairClockGate j false, pairClockGate i true] T := by
    simp [clockGateProduct, mul_comm]
  simp [gatedProductRun, h]

public theorem MixedGate : SKSharp.EL.MixedGateStatement := by
  intro s i j hij b
  cases b
  · exact mixed_gate_false s i j hij
  · obtain ⟨rows, hLength, hRows⟩ := mixed_gate_false s j i hij.symm
    refine ⟨rows, hLength, fun p => ?_⟩
    change physicalInterior.indicator
      (fun q => combGateResponse s.D s.time.1 s.Q mLeft mRight (fun _ => 1)
        (jointTree (emptyTimes q)) q i j true false) p = _
    simpa only [mixed_gate_commute s] using hRows p

end

end SKSharp.EarlyLong.Proofs
