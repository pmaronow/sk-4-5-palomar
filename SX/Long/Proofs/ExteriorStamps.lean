module
public import SX.Long.Statements.Exterior

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Cavity UpperFlank LongTwig
open SKSharp.Long SKSharp.Long.Exterior

noncomputable section

set_option maxHeartbeats 600000

private theorem free_atomless (d : Row) (q : Level) : freeMeasure d.D {q} = 0 :=
  actualFree_atomless d.geo.clock d.geo.mass q

private theorem base_nodes (f : Panel) : f.base.forkNodes = {f.old, f.pivot} := by
  ext q
  simp [Panel.base, Exterior.tree, historyTree, history, comb_forks]

private theorem pivot_ne_old (f : Panel) : f.pivot ≠ f.old := by
  simpa [history] using (List.nodup_cons.mp f.comb.unique).1

private theorem old_mem (f : Panel) : f.old ∈ f.base.forkNodes := by
  rw [base_nodes]
  simp

private theorem pivot_mem (f : Panel) : f.pivot ∈ f.base.forkNodes := history_pivot

private theorem retime_base (f : Panel) (τ : Times) :
    f.base.retimeClocks τ = tree (τ f.pivot) (τ f.old) := by
  simp [Panel.base, Exterior.tree, historyTree, history, comb_cons, comb_empty,
    CompactTree.retimeClocks, CompactForest.retimeClocks, SKSharp.Scalar.scalarPairTree]

private theorem strict_comb (z : LongList) (hz : strict z) : StrictAt 0 (tree z.1 z.2) := by
  simpa [StrictAt, Sites.Before, Exterior.tree, historyTree, history, comb_cons, comb_empty,
    CompactTree.orderedForks, CompactTree.orderedForest, CompactTree.twig,
    SKSharp.Scalar.scalarPairTree] using And.intro hz.1 hz.2.1

private theorem pair_root (f : Panel) (z : LongList) : f.atPair z 0 = 0 := by
  unfold Panel.atPair rootPanelAt
  rw [panelAt_at_free f.base (f.clocks z) (Function.update id 0 0) f.comb.root (by norm_num)]
  simp

private theorem pair_top (f : Panel) (z : LongList) : f.atPair z 1 = 1 :=
  panelAt_at_top f.base (f.clocks z) (Function.update id 0 0) f.comb.top

private theorem pair_old (f : Panel) (z : LongList) : f.atPair z f.old = z.2 := by
  unfold Panel.atPair rootPanelAt
  rw [panelAt_of_mem _ _ _ (old_mem f)]
  simp [Panel.clocks, (pivot_ne_old f).symm]

private theorem pair_pivot (f : Panel) (z : LongList) : f.atPair z f.pivot = z.1 := by
  unfold Panel.atPair rootPanelAt
  rw [panelAt_of_mem _ _ _ (pivot_mem f)]
  simp [Panel.clocks]

private theorem pair_base (f : Panel) (z : LongList) :
    f.base.retimeClocks (f.atPair z) = tree z.1 z.2 := by
  rw [retime_base, pair_pivot, pair_old]

private theorem assigned_at_pair (f : Panel) (z : LongList) (hz : strict z) :
    Assigned a b f.pivot 0 (history f.old) (f.atPair z) := by
  refine ⟨pair_root f z, pair_top f z, ?_, ?_⟩
  · rw [pair_pivot]
    exact hz.2.2
  · change StrictAt 0 (f.base.retimeClocks (f.atPair z))
    rw [pair_base]
    exact strict_comb z hz

private theorem response_routes (d : Row) (f : Panel) (z : LongList) (hz : strict z) :
    response d f z = (f.all.map fun r => if f.off r then route d f r z else 0).sum := by
  unfold Exterior.response
  rw [← pair_base f z, ← pair_pivot f z]
  exact offResponse_routes d.D d.ht.1 d.Q (free_atomless d) f.comb
    (assigned_at_pair f z hz) (oldClip d z)

private structure SlotConditions (f : Panel) (z : LongList) (r : Route X) (τ : Times) : Prop where
  root : τ 0 = 0
  top : τ 1 = 1
  old : τ f.old = z.2
  pivot : τ f.pivot = z.1
  free : ∀ q ∈ r.freeSlots, τ q ≠ z.2 ∧ τ q ≠ z.1

private theorem slot_conditions_ae (d : Row) (f : Panel) (z : LongList)
    {r : Route X} (hr : r ∈ f.all) :
    SlotsAE (freeMeasure d.D) (SlotConditions f z r) r.freeSlots (f.atPair z) := by
  let known := insert 1 (insert 0 f.base.forkNodes)
  have hFixed : SlotsAE (freeMeasure d.D) (fun τ => ∀ q ∈ known.toList, τ q = f.atPair z q)
      r.freeSlots (f.atPair z) := by
    apply SlotsAE.forall_list
    intro q hq
    apply SlotsAE.eq_on_untouched
    rcases Finset.mem_insert.mp (Finset.mem_toList.mp hq) with rfl | hq
    · exact f.comb.route_top hr
    · exact fun h => freeSlots_disjoint f.comb.fresh hr h hq
  have hFree : SlotsAE (freeMeasure d.D) (fun τ => ∀ q ∈ r.freeSlots, τ q ≠ z.2 ∧ τ q ≠ z.1)
      r.freeSlots (f.atPair z) := by
    apply SlotsAE.forall_list
    intro q hq
    exact SlotsAE.and _ _ (SlotsAE.avoid_fixed (free_atomless d) _ _ q z.2 hq)
      (SlotsAE.avoid_fixed (free_atomless d) _ _ q z.1 hq)
  refine SlotsAE.mono _ _ (SlotsAE.and _ _ hFixed hFree) ?_
  intro τ ⟨h, hFree⟩
  have hOld : f.old ∈ known.toList := by simp [known, base_nodes]
  have hPivot : f.pivot ∈ known.toList := by simp [known, base_nodes]
  exact ⟨(h 0 (by simp [known])).trans (pair_root f z),
    (h 1 (by simp [known])).trans (pair_top f z), (h _ hOld).trans (pair_old f z),
    (h _ hPivot).trans (pair_pivot f z), hFree⟩

private theorem slots_base {f : Panel} {z : LongList} {r : Route X} {τ : Times}
    (h : SlotConditions f z r τ) : f.base.retimeClocks τ = tree z.1 z.2 := by
  rw [retime_base, h.pivot, h.old]

private theorem slots_strict_base {f : Panel} {z : LongList} {r : Route X} {τ : Times}
    (h : SlotConditions f z r τ) (hz : strict z) : StrictAt (τ 0) (f.base.retimeClocks τ) := by
  rw [slots_base h, h.root]
  exact strict_comb z hz

private theorem shared_clocks {f : Panel} {z : LongList} {r : Route X} (hr : r ∈ f.all)
    {τ : Times} (h : SlotConditions f z r τ) (hz : strict z) (x y : X) :
    ((r.tree.retimeClocks τ).sharedLevel x y = z.2 ↔ r.tree.sharedLevel x y = f.old) ∧
    ((r.tree.retimeClocks τ).sharedLevel x y = z.1 ↔ r.tree.sharedLevel x y = f.pivot) := by
  rw [CompactTree.retime_sharedLevel τ h.top]
  let q := r.tree.sharedLevel x y
  have hq : q ∈ insert 1 r.tree.forkNodes := sharedLevel_in_slots x y r.tree
  have ho : f.old ≠ 1 := fun he => f.comb.top (he ▸ old_mem f)
  have hp : f.pivot ≠ 1 := fun he => f.comb.top (he ▸ pivot_mem f)
  change (τ q = z.2 ↔ q = f.old) ∧ (τ q = z.1 ↔ q = f.pivot)
  rcases Finset.mem_insert.mp hq with hq | hq
  · rw [hq, h.top]
    simp [ho.symm, hp.symm, (hz.2.1.trans hz.2.2).ne', hz.2.2.ne']
  rcases (route_has_slot hr q).mp hq with hq | hq
  · have hFresh := freeSlots_disjoint f.comb.fresh hr hq
    have neOld : q ≠ f.old := fun he => hFresh (he.symm ▸ Finset.mem_insert_of_mem (old_mem f))
    have nePivot : q ≠ f.pivot := fun he => hFresh (he.symm ▸ Finset.mem_insert_of_mem (pivot_mem f))
    simp [(h.free q hq).1, (h.free q hq).2, neOld, nePivot]
  rw [base_nodes, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with hq | hq
  · rw [hq, h.old]
    simp [hz.2.1.ne, (pivot_ne_old f).symm]
  · rw [hq, h.pivot]
    simp [hz.2.1.ne', pivot_ne_old f]

private theorem route_labels {f : Panel} {r : Route X} (hr : r ∈ f.all) (τ : Times) :
    (r.tree.retimeClocks τ).labels = (active {f.i, f.j}).val := by
  rw [CompactTree.retime_labels]
  exact f.comb.route_labels hr

private theorem retained_shared {f : Panel} {r : Route X} (hr : r ∈ f.all) {τ : Times}
    (ho : (r.tree.retimeClocks τ).orderedForks) (x y : O) :
    (r.tree.retimeClocks τ).sharedLevel (.inl x) (.inl y) =
      (f.base.retimeClocks τ).sharedLevel (.inl x) (.inl y) := by
  let keep (v : X) := v ∈ emptyNames O
  have hTrim : r.tree.trimKeep keep = some f.base := by
    refine (route_prune (keep := keep) ?_ hr).trans ?_
    · intro v hv
      apply avoids_old {f.i, f.j}
      rw [← f.comb.tags_eq]
      exact List.mem_map_of_mem hv
    · apply f.base.trimKeep_all_reduced keep (comb_reduced _ _ _ f.pivot)
      intro v hv
      change v ∈ (emptyNames O).val
      exact (show f.base.labels = _ from f.comb.names) ▸ hv
  have hRetimed : (r.tree.retimeClocks τ).trimKeep keep = some (f.base.retimeClocks τ) := by
    rw [CompactTree.retime_trim, hTrim, Option.map_some]
  have hCount := old_once (route_labels hr τ)
  have hk (v : O) : keep (.inl v) := active_original ∅ v
  exact ((r.tree.retimeClocks τ).trim_pair_geometry keep _ ho (hk x) (hk y)
    (hCount _ (hk x)) (hCount _ (hk y)) hRetimed).2

private theorem side_current_level (p q : Level) (c h : Bool) :
    (tree p q).sharedLevel (.inl (side c)) (.inl (current h)) = q := by
  cases c <;> cases h <;>
    simp [Exterior.tree, historyTree, history, comb_cons, comb_empty, SKSharp.Scalar.scalarPairTree,
      CompactTree.sharedLevel, CompactTree.sharedLevelForest, CompactTree.labels,
      CompactTree.forestLabels, CompactTree.twig, Exterior.a, Exterior.b, side, current]

private theorem side_opposite_level (p q : Level) (c : Bool) :
    (tree p q).sharedLevel (.inl (side c)) (.inl (side (!c))) = q := by
  cases c <;>
    simp [Exterior.tree, historyTree, history, comb_cons, comb_empty, SKSharp.Scalar.scalarPairTree,
      CompactTree.sharedLevel, CompactTree.sharedLevelForest, CompactTree.labels,
      CompactTree.forestLabels, CompactTree.twig, Exterior.a, Exterior.b, side, current]

private theorem current_opposite_level (p q : Level) (h : Bool) :
    (tree p q).sharedLevel (.inl (current h)) (.inl (current (!h))) = p := by
  cases h <;>
    simp [Exterior.tree, historyTree, history, comb_cons, comb_empty, SKSharp.Scalar.scalarPairTree,
      CompactTree.sharedLevel, CompactTree.sharedLevelForest, CompactTree.labels,
      CompactTree.forestLabels, CompactTree.twig, Exterior.a, Exterior.b, side, current]

private theorem shared_above_trans {Y : Type} (V : CompactTree Y) (hn : V.labels.Nodup)
    (ho : V.orderedForks) {t : Level} {x y z : Y} (hxy : t < V.sharedLevel x y)
    (hyz : t < V.sharedLevel y z) : t < V.sharedLevel x z := by
  induction V using CompactTree.rec (motive_2 := fun P =>
    ∀ (p : Level), (CompactTree.forestLabels P).Nodup → CompactTree.orderedForest p P →
      ∀ U ∈ P.trees, t < U.sharedLevel x y → t < U.sharedLevel y z → t < U.sharedLevel x z) with
  | leaf A => exact hxy
  | fork p P ih =>
    by_cases hp : t < p
    · exact CompactTree.forksAfter_sharedLevel_gt t (hp.trans_le p.property.2) x z (.fork p P)
        ⟨hp, CompactForest.forestAfter_of_orderedForest t p hp.le P ho⟩
    have locate (v w : Y) (h : t < (CompactTree.fork p P).sharedLevel v w) :
        ∃ U ∈ P.trees, v ∈ U.labels ∧ w ∈ U.labels := by
      by_contra! hNone
      have he := P.noSameChild_level p v w (fun U hU hBoth => hNone U hU hBoth.1 hBoth.2)
      exact hp (by simpa only [CompactTree.sharedLevel, he] using h)
    obtain ⟨U, hU, hx, hy⟩ := locate x y hxy
    obtain ⟨W, hW, hy', hz⟩ := locate y z hyz
    have hUW := CompactForest.unique_label_child hn hU hW hy hy'
    subst W
    have hlevel {v w : Y} (hv : v ∈ U.labels) (hw : w ∈ U.labels) :
        (CompactTree.fork p P).sharedLevel v w = U.sharedLevel v w :=
      CompactForest.sameChild_level hn p hU hv hw
    rw [hlevel hx hz]
    exact ih p hn ho U hU (hlevel hx hy ▸ hxy) (hlevel hy hz ▸ hyz)
  | nil =>
    rename_i p hn ho U hU hxy hyz
    exact (List.not_mem_nil hU).elim
  | cons U P ihU ihP =>
    rename_i p hn ho V hV hxy hyz
    obtain ⟨hnU, hnP, _⟩ := Multiset.nodup_add.mp hn
    have ho := (ordered_cons p U P).mp ho
    rcases List.mem_cons.mp hV with rfl | hV
    · exact ihU hnU ho.1.2 hxy hyz
    · exact ihP p hnP ho.2 V hV hxy hyz

private theorem shared_across {Y : Type} (V : CompactTree Y) (hn : V.labels.Nodup)
    (ho : V.orderedForks) {c h x : Y} {q : Level} (hch : V.sharedLevel c h = q)
    (hcx : q < V.sharedLevel c x) : V.sharedLevel h x = q := by
  apply le_antisymm
  · by_contra! hFar
    rw [CompactTree.sharedLevel_comm h x V] at hFar
    have hh : q < V.sharedLevel c h := shared_above_trans V hn ho hcx hFar
    exact (lt_irrefl q) (hch ▸ hh)
  · by_contra! hNear
    have hhc : V.sharedLevel h x < V.sharedLevel h c := by
      rwa [CompactTree.sharedLevel_comm h c V, hch]
    exact (lt_irrefl _) (shared_above_trans V hn ho hhc (hNear.trans hcx))

private theorem shared_child_iff {Y : Type} (V : CompactTree Y) (hn : V.labels.Nodup)
    (ho : V.orderedForks) {c h x : Y} {q : Level} (hch : V.sharedLevel c h = q) :
    q < V.sharedLevel c x ↔ V.sharedLevel c x ≠ q ∧ V.sharedLevel h x = q := by
  refine ⟨fun hcx => ⟨hcx.ne', shared_across V hn ho hch hcx⟩, ?_⟩
  rintro ⟨hne, hhx⟩
  apply lt_of_le_of_ne _ hne.symm
  by_contra! hcx
  exact (lt_irrefl _) (shared_above_trans V hn ho (hch.symm ▸ hcx) (hhx.symm ▸ hcx))

private structure PrescribedLevels (z : LongList) (V : Tree) : Prop where
  side_current : ∀ c h : Bool, V.sharedLevel (.inl (side c)) (.inl (current h)) = z.2
  side_opposite : ∀ c : Bool, V.sharedLevel (.inl (side c)) (.inl (side (!c))) = z.2
  current_opposite : ∀ h : Bool, V.sharedLevel (.inl (current h)) (.inl (current (!h))) = z.1

private theorem prescribed_levels {f : Panel} {z : LongList} {r : Route X} (hr : r ∈ f.all)
    {τ : Times} (hτ : SlotConditions f z r τ) (ho : (r.tree.retimeClocks τ).orderedForks) :
    PrescribedLevels z (r.tree.retimeClocks τ) := by
  have hl (x y : O) := (retained_shared hr ho x y).trans (by rw [slots_base hτ])
  exact ⟨fun c h => (hl _ _).trans (side_current_level z.1 z.2 c h),
    fun c => (hl _ _).trans (side_opposite_level z.1 z.2 c),
    fun h => (hl _ _).trans (current_opposite_level z.1 z.2 h)⟩

private theorem assigned_iff_hit {f : Panel} {z : LongList} {r : Route X} (hr : r ∈ f.all)
    {τ : Times} (hτ : SlotConditions f z r τ) (hz : strict z)
    (ho : (r.tree.retimeClocks τ).orderedForks) (u : Choice) :
    LongTwig.assigned f.i f.j u z.1 z.2 (r.tree.retimeClocks τ) ↔ f.hit r u := by
  rcases u with ⟨c, h, e, g⟩
  let V := r.tree.retimeClocks τ
  have hn : V.labels.Nodup := (route_labels hr τ).symm ▸ (active {f.i, f.j}).nodup
  have hl := prescribed_levels hr hτ ho
  have hPivot' : V.sharedLevel (.inl (current (!h))) (.inl (current h)) = z.1 := by
    rw [CompactTree.sharedLevel_comm, hl.current_opposite h]
  have atOld (x y : X) : V.sharedLevel x y = z.2 ↔ r.tree.sharedLevel x y = f.old :=
    (shared_clocks hr hτ hz x y).1
  have atPivot (x y : X) : V.sharedLevel x y = z.1 ↔ r.tree.sharedLevel x y = f.pivot :=
    (shared_clocks hr hτ hz x y).2
  change LongTwig.assigned f.i f.j (c, h, e, g) z.1 z.2 V ↔ f.hit r (c, h, e, g)
  simp only [LongTwig.assigned, Panel.hit, shared_child_iff V hn ho (hl.side_current c h),
    shared_child_iff V hn ho (hl.current_opposite h), shared_child_iff V hn ho hPivot',
    ne_eq, atOld, atPivot, and_assoc]

private theorem disjoint_later (V : Tree) (hn : V.labels.Nodup) (ho : V.orderedForks)
    {t : Level} {x y w : X} (hxy : V.sharedLevel x y ≤ t) (hx : t < V.sharedLevel x w)
    (hy : t < V.sharedLevel y w) : False := by
  rw [CompactTree.sharedLevel_comm y w V] at hy
  exact hxy.not_gt (shared_above_trans V hn ho hx hy)

private theorem assigned_unique {V : Tree} (hn : V.labels.Nodup) (ho : V.orderedForks)
    {z : LongList} (hz : strict z) (hl : PrescribedLevels z V) {i j : ℕ} {u v : Choice}
    (hu : LongTwig.assigned i j u z.1 z.2 V) (hv : LongTwig.assigned i j v z.1 z.2 V) :
    u = v := by
  rcases u with ⟨c, h, e, g⟩
  rcases v with ⟨c', h', e', g'⟩
  obtain ⟨he, hg, hm, _⟩ := hu
  obtain ⟨he', hg', hm', hn'⟩ := hv
  have heq : e = e' := by
    by_contra hne
    have hOpp : e = !e' := Bool.eq_not_iff.mpr hne
    rw [hOpp] at he
    exact disjoint_later V hn ho (hl.side_current c h').le he (hz.2.1.trans hm')
  have hgq : g = g' := by
    by_contra hne
    have hOpp : g = !g' := Bool.eq_not_iff.mpr hne
    rw [hOpp] at hg
    exact disjoint_later V hn ho (hl.side_current c (!h')).le hg (hz.2.1.trans hn')
  subst e'
  subst g'
  have hcq : c = c' := by
    by_contra hne
    have hOpp : c' = !c := Bool.eq_not_iff.mpr (Ne.symm hne)
    rw [hOpp] at he'
    exact disjoint_later V hn ho (hl.side_opposite c).le he he'
  have hhq : h = h' := by
    by_contra hne
    have hOpp : h' = !h := Bool.eq_not_iff.mpr (Ne.symm hne)
    rw [hOpp] at hm'
    exact disjoint_later V hn ho (hl.current_opposite h).le hm hm'
  rw [hcq, hhq]

private theorem exterior_split {V : Tree} (hn : V.labels.Nodup) (ho : V.orderedForks)
    {z : LongList} (hz : strict z) (hl : PrescribedLevels z V) (i : ℕ) (c h e : Bool)
    (he : z.2 < V.sharedLevel (.inl (side c)) (mark i e))
    (hm : z.1 < V.sharedLevel (.inl (current h)) (mark i (!e))) :
    V.sharedLevel (markLeft i) (markRight i) = z.2 := by
  have hc : V.sharedLevel (.inl (current h)) (.inl (side c)) = z.2 := by
    rw [CompactTree.sharedLevel_comm, hl.side_current c h]
  have hm' := shared_across V hn ho hc (hz.2.1.trans hm)
  have hSplit := shared_across V hn ho hm' he
  cases e <;> simpa [markLeft, markRight, CompactTree.sharedLevel_comm] using hSplit

private theorem hit_off {f : Panel} {z : LongList} {r : Route X} (hr : r ∈ f.all)
    {τ : Times} (hτ : SlotConditions f z r τ) (hz : strict z)
    (ho : (r.tree.retimeClocks τ).orderedForks) {u : Choice} (hu : f.hit r u) : f.off r := by
  let V := r.tree.retimeClocks τ
  have hn : V.labels.Nodup := (route_labels hr τ).symm ▸ (active {f.i, f.j}).nodup
  have hl := prescribed_levels hr hτ ho
  obtain ⟨hi, hj, hmi, hmj⟩ := (assigned_iff_hit hr hτ hz ho u).mpr hu
  have off_of_split (m : ℕ) (hs : V.sharedLevel (markLeft m) (markRight m) = z.2) :
      ¬r.tree.shareLeaf (markLeft m) (markRight m) ∧
        r.tree.sharedLevel (markLeft m) (markRight m) ≠ f.pivot := by
    refine ⟨fun hShare => ?_, fun hPivot => ?_⟩
    · have ht := V.sharedLevel_eq_one_of_share _ _ hn ((CompactTree.retime_shareLeaf τ _ _ r.tree).mpr hShare)
      exact (hz.2.1.trans hz.2.2).ne (hs.symm.trans ht)
    · exact hz.2.1.ne (hs.symm.trans ((shared_clocks hr hτ hz _ _).2.mpr hPivot))
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact off_of_split _ (exterior_split hn ho hz hl _ _ _ _ hi hmi)
  · exact off_of_split _ (exterior_split hn ho hz hl _ _ _ _ hj hmj)

private def restricted_test (d : Row) (f : Panel) (u : Choice) (z : LongList) (V : Tree) : ℝ :=
  if LongTwig.assigned f.i f.j u z.1 z.2 V then
    pairTest d.D d.ht.1 d.Q a b (oldClip d z) f.i f.j V
  else 0

private theorem restricted_measurable (d : Row) (f : Panel) (u : Choice) (z : LongList) :
    TreeTestMeasurable (fun _ : Unit => restricted_test d f u z) := by
  intro P
  let _ := CompactShape.clockBorel P
  have hLt (x y : X) (q : Level) : MeasurableSet {s : Unit × CompactShape.clocks P |
      q < (CompactShape.realize P s.2).sharedLevel x y} :=
    measurableSet_lt measurable_const
      ((CompactShape.continuous_sharedLevel x y P).measurable.comp measurable_snd)
  have hAssigned : MeasurableSet {s : Unit × CompactShape.clocks P |
      LongTwig.assigned f.i f.j u z.1 z.2 (CompactShape.realize P s.2)} := by
    dsimp only [LongTwig.assigned]
    exact (hLt _ _ _).inter ((hLt _ _ _).inter ((hLt _ _ _).inter (hLt _ _ _)))
  exact Measurable.ite hAssigned (pairTest_meas d.D d.ht.1 d.Q a b
    (g := fun _ : Unit => oldClip d z) (fun _ => measurable_const) f.i f.j P) measurable_const

private theorem joint_eq (z : LongList) :
    jointTree (j := 1) (fun _ => z.2, z.1) = tree z.1 z.2 := by
  simp [jointTree, jointPast, Exterior.tree, historyTree, history, side, current,
    Exterior.a, Exterior.b, List.ofFn_succ]

private theorem literal_stamped (d : Row) (f : Panel) (u : Choice) (z : LongList) (hz : strict z) :
    LongTwig.literal d.D d.ht.1 d.Q d.H f.i f.j u z.1 z.2 =
      stampedRun (.ofFree d.D.s (freeMeasure d.D)) 0 f.slots f.base (f.atPair z) f.pivot
        (offGates O f.i f.j) (restricted_test d f u z) := by
  have : IsFiniteMeasure (freeMeasure d.D) := by unfold freeMeasure; infer_instance
  let w := CompactWeights.ofFree d.D.s (freeMeasure d.D)
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure d.D))
  obtain ⟨C, hC, hG⟩ := finite_bound (oldClip d z)
  have hB : 0 ≤ cumulantBound {f.i, f.j} * (C * 2 ^ ({f.i, f.j} : Labels).card) := by
    unfold cumulantBound
    positivity
  have hb (V : Tree) : ‖restricted_test d f u z V‖ ≤
      cumulantBound {f.i, f.j} * (C * 2 ^ ({f.i, f.j} : Labels).card) := by
    by_cases hA : LongTwig.assigned f.i f.j u z.1 z.2 V
    · simpa only [restricted_test, ite_eq_left hA] using
        pairTest_bound d.D d.ht.1 d.Q a b hC hG f.i f.j V
    · simpa only [restricted_test, ite_eq_right hA, norm_zero] using hB
  have hσ := assigned_at_pair f z hz
  have hs := run_eq_stamped w (free_atomless d) (CompactWeights.ofFree_bounded d.D.s _)
    (CompactWeights.ofFree_left_measurable d.D.s _) (CompactWeights.ofFree_right_measurable d.D.s _)
    0 f.slots f.base f.comb.fresh (f.atPair z) hσ.top f.pivot (pivot_mem f) f.comb.fresh_top
    hσ.unique (offGates O f.i f.j) (restricted_test d f u z) (restricted_measurable d f u z) _ hB hb
  rw [pair_root, pair_base, pair_pivot, f.comb.tags_eq, f.order] at hs
  refine Eq.trans ?_ hs
  unfold LongTwig.literal
  rw [joint_eq]
  apply Sites.run_congr (keep := fun _ => False) _ (fun _ _ => id) _ _ (strict_comb z hz).2
  intro V hV _ _
  by_cases hA : LongTwig.assigned f.i f.j u z.1 z.2 V
  · simp only [restricted_test, ite_eq_left hA, pairTest, endpointCubicTest, LongTwig.payoff,
      productMoment, oldClip, Exterior.a, Exterior.b,
      endpointProductMoment_ordered d.D d.ht.1 id (LongTwig.seed d.D d.H z.2) {f.i, f.j} V hV,
      id_eq]
  · simp only [restricted_test, ite_eq_right hA, mul_zero]

private theorem restricted_integral (d : Row) (f : Panel) (u : Choice) (z : LongList)
    (hz : strict z) {r : Route X} (hr : r ∈ f.all) :
    integrateSlots (freeMeasure d.D)
      (r.panel (.ofFree d.D.s (freeMeasure d.D)) (restricted_test d f u z))
      r.freeSlots (f.atPair z) = if f.hit r u then route d f r z else 0 := by
  let w := CompactWeights.ofFree d.D.s (freeMeasure d.D)
  let F := pairTest d.D d.ht.1 d.Q a b (oldClip d z) f.i f.j
  have hI : integrateSlots w.free (r.panel w (restricted_test d f u z)) r.freeSlots (f.atPair z) =
      integrateSlots w.free (fun τ => if f.hit r u then r.panel w F τ else 0) r.freeSlots (f.atPair z) := by
    apply SlotsAE.integrateSlots_congr
    refine SlotsAE.mono _ _ (slot_conditions_ae d f z hr) ?_
    intro τ hτ
    have hBase := slots_strict_base hτ hz
    rw [panel_eq w _ hr τ hBase, panel_eq w F hr τ hBase]
    by_cases hOrdered : StrictAt (τ 0) (r.tree.retimeClocks τ)
    · have hA := assigned_iff_hit hr hτ hz hOrdered.2 u
      by_cases hu : f.hit r u
      · simp only [ite_eq_left hOrdered, restricted_test, ite_eq_left hu, ite_eq_left (hA.mpr hu), F]
      · simp only [ite_eq_left hOrdered, restricted_test, ite_eq_right hu, ite_eq_right (hu ∘ hA.mp), mul_zero]
    · simp only [ite_eq_right hOrdered, ite_self]
  change integrateSlots w.free _ r.freeSlots (f.atPair z) = _
  rw [hI]
  by_cases hu : f.hit r u
  · simp only [ite_eq_left hu]
    rfl
  · simp only [ite_eq_right hu, integrateSlots_zero]

private theorem literal_routes (d : Row) (f : Panel) (u : Choice) (z : LongList) (hz : strict z) :
    LongTwig.literal d.D d.ht.1 d.Q d.H f.i f.j u z.1 z.2 =
      (f.all.map fun r => if f.hit r u then (if f.off r then route d f r z else 0) else 0).sum := by
  rw [literal_stamped d f u z hz]
  unfold stampedRun
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  change clockGateProduct (hardClockGate f.pivot) (offGates O f.i f.j) r.tree *
    integrateSlots (freeMeasure d.D) (r.panel (.ofFree d.D.s (freeMeasure d.D)) (restricted_test d f u z))
      r.freeSlots (f.atPair z) = _
  rw [restricted_integral d f u z hz hr]
  by_cases hu : f.hit r u
  · simp only [ite_eq_left hu]
    exact off_stamp d.D d.ht.1 d.Q
      (.ofFree d.D.s (freeMeasure d.D)) r (f.atPair z) (a₀ := a) (b₀ := b)
      (i := f.i) (j := f.j) (p := f.pivot) (G := oldClip d z)
  · simp only [ite_eq_right hu, mul_zero]

private theorem nonzero_route_realized (d : Row) (f : Panel) (z : LongList) (hz : strict z)
    {r : Route X} (hr : r ∈ f.all) (hv : route d f r z ≠ 0) :
    ∃ τ : Times, SlotConditions f z r τ ∧ StrictAt (τ 0) (r.tree.retimeClocks τ) := by
  by_contra! hAbsent
  apply hv
  let w := CompactWeights.ofFree d.D.s (freeMeasure d.D)
  let F := pairTest d.D d.ht.1 d.Q a b (oldClip d z) f.i f.j
  change integrateSlots w.free (r.panel w F) r.freeSlots (f.atPair z) = 0
  rw [← integrateSlots_zero w.free r.freeSlots (f.atPair z)]
  apply SlotsAE.integrateSlots_congr
  refine SlotsAE.mono _ _ (slot_conditions_ae d f z hr) ?_
  intro τ hτ
  rw [panel_eq w F hr τ (slots_strict_base hτ hz), ite_eq_right (hAbsent τ hτ)]

private theorem split_route (d : Row) (f : Panel) (z : LongList) (hz : strict z)
    {r : Route X} (hr : r ∈ f.all) :
    (if f.off r then route d f r z else 0) =
      (if f.off r ∧ ¬∃ u, f.hit r u then route d f r z else 0) +
        ∑ u : Choice, (if f.hit r u then (if f.off r then route d f r z else 0) else 0) := by
  by_cases hv : route d f r z = 0
  · simp [hv]
  by_cases hh : ∃ u, f.hit r u
  · obtain ⟨u, hu⟩ := hh
    obtain ⟨τ, hτ, ho⟩ := nonzero_route_realized d f z hz hr hv
    have hn := (route_labels hr τ).symm ▸ (active (O := O) {f.i, f.j}).nodup
    have hl := prescribed_levels hr hτ ho.2
    have hUnique (v : Choice) (h : f.hit r v) : v = u :=
      assigned_unique hn ho.2 hz hl ((assigned_iff_hit hr hτ hz ho.2 v).mpr h)
        ((assigned_iff_hit hr hτ hz ho.2 u).mpr hu)
    have hoff := hit_off hr hτ hz ho.2 hu
    have hRest : ¬(f.off r ∧ ¬∃ v, f.hit r v) := fun h => h.2 ⟨u, hu⟩
    simp only [ite_eq_left hoff, ite_eq_right hRest, zero_add]
    symm
    rw [Finset.sum_eq_single u]
    · simp [hu]
    · intro v _ hvu
      exact ite_eq_right (fun h => hvu (hUnique v h))
    · simp
  · have hNone (u : Choice) : ¬f.hit r u := fun hu => hh ⟨u, hu⟩
    simp [hNone]

private theorem sum_filter {Y : Type} (L : List Y) (p : Y → Prop) [DecidablePred p] (F : Y → ℝ) :
    ((L.filter fun r => decide (p r)).map F).sum = (L.map fun r => if p r then F r else 0).sum := by
  induction L with
  | nil => rfl
  | cons r L ih => by_cases hp : p r <;> simp [hp, ih]

private theorem sum_choices_list {Y : Type} (L : List Y) (F : Choice → Y → ℝ) :
    (∑ u : Choice, (L.map (F u)).sum) = (L.map fun r => ∑ u : Choice, F u r).sum := by
  induction L with
  | nil => simp
  | cons r L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

public theorem ExteriorStamps : SKSharp.Long.Exterior.StampsStatement := by
  intro d f z hz
  rw [response_routes d f z hz]
  have hLiteral (u : Choice) := literal_routes d f u z hz
  simp_rw [hLiteral]
  rw [sum_choices_list, regular, Panel.rest, sum_filter, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left (fun r hr => split_route d f z hz hr))

end

end SKSharp.Long.Proofs
