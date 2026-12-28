module
public import SX.Lower.Statements.Mixed
import ShortMixedTrimAnchorPick
import PlacementMultiplicity
import PlacementWindow
import PlacementRoutePrune
import KSitesFreezeGeometry
import KScalarPairMarginal
import KCompactRetimingTrim
import KScalarSymbolicSlot
import KSitesMovingGeometry
import KSpineRetainedLocality
import ShortMixedAnchor
import ShortMixedAnchorTrim
import PlacementComb
import KMovingSpineChart
import HeatCubicArmNames
import KIndexedRetainedRun
import KCompactChoiceSupport
import SpineLevel
import SpineOrder
import KCompactWindowFrame
import SitesMarginal
import PlacementFlatten
import PlacementOrder
import ShortThermalOppositeArm

namespace SKSharp.Lower.Proofs

open SKSharp.Low SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.CompactTree
open SKSharp.Scalar SKSharp.Thermal SKSharp.Heat.MarkedNames SKSharp.Heat.Sites

section Generic
variable {X : Type}

private theorem cross_eq (S : Spine X) (T : CompactTree X) (hn : (S.plug T).labels.Nodup)
    {x x' y : X} (hx : x ∈ T.labels) (hx' : x' ∈ T.labels) (hy : y ∉ T.labels) :
    (S.plug T).sharedLevel x y = (S.plug T).sharedLevel x' y := by
  induction S with
  | hole =>
    cases T with
    | leaf A => rfl
    | fork q cs =>
      have h1 : ¬(x ∈ forestLabels cs ∧ y ∈ forestLabels cs) := fun h => hy h.2
      have h2 : ¬(x' ∈ forestLabels cs ∧ y ∈ forestLabels cs) := fun h => hy h.2
      change sharedLevelForest x y q cs = sharedLevelForest x' y q cs
      rw [Rearranged.skip _ h1, Rearranged.skip _ h2]
  | fork p L S R ih =>
    have hSide := (Spine.fork p L S R).omitsOutside_of_plug_nodup T hn hx
    have hSide' := (Spine.fork p L S R).omitsOutside_of_plug_nodup T hn hx'
    have hN : (S.plug T).labels.Nodup := by
      simp only [Spine.plug,CompactTree.labels,Spine.append_labels,forestLabels,Multiset.nodup_add] at hn
      exact hn.2.1.1
    have hxS : x ∈ (S.plug T).labels := S.mem_plug T hx
    have hxS' : x' ∈ (S.plug T).labels := S.mem_plug T hx'
    have h₁ : ¬(x∈forestLabels L ∧ y∈forestLabels L) := fun h => hSide.1 h.1
    have h₂ : ¬(x∈forestLabels R ∧ y∈forestLabels R) := fun h => hSide.2.2 h.1
    have h₁' : ¬(x'∈forestLabels L ∧ y∈forestLabels L) := fun h => hSide'.1 h.1
    have h₂' : ¬(x'∈forestLabels R ∧ y∈forestLabels R) := fun h => hSide'.2.2 h.1
    simp only [Spine.plug,sharedLevel,Rearranged.append_level,sharedLevelForest]
    rw [Rearranged.skip _ h₂, Rearranged.skip _ h₂', Rearranged.skip _ h₁, Rearranged.skip _ h₁']
    by_cases hyS : y ∈ (S.plug T).labels
    · simp only [hxS, hxS', hyS, and_self, ↓reduceIte]
      exact ih hN
    · simp only [hyS, and_false, ↓reduceIte]

private theorem sub_ge (S : Spine X) (z : ClockLevel) (cs : CompactForest X)
    (ho : (S.plug (.fork z cs)).orderedForks) (hn : (S.plug (.fork z cs)).labels.Nodup)
    {x y : X} (hx : x ∈ forestLabels cs) (hy : y ∈ forestLabels cs) :
    z ≤ (S.plug (.fork z cs)).sharedLevel x y := by
  have hOut := S.omitsOutside_of_plug_nodup (.fork z cs) hn (x := y) hy
  rw [S.sharedLevel_plug (.fork z cs) x y hx hy hOut]
  have hBo := S.strict_plug_split (.fork z cs) ho
  have hW := Deletion.from_strict hBo
  exact CompactTree.sharedLevel_ge_of_forksAtLeast x y z _
    (CompactTree.forksAtLeast_of_ordered _ (show Deletion.Ordered z (.fork z cs) from ⟨le_rfl,hW.2⟩))

private theorem sub_through (S : Spine X) (z p : ClockLevel) (cs : CompactForest X)
    (ho : (S.plug (.fork z cs)).orderedForks) (hn : (S.plug (.fork z cs)).labels.Nodup)
    (hpz : p ≤ z) {x m y : X} (hx : x ∈ forestLabels cs) (hm : m ∈ forestLabels cs)
    (hmy : p ≤ (S.plug (.fork z cs)).sharedLevel m y) :
    p ≤ (S.plug (.fork z cs)).sharedLevel x y := by
  by_cases hy : y ∈ forestLabels cs
  · exact hpz.trans (sub_ge S z cs ho hn hx hy)
  · rw [cross_eq S (.fork z cs) hn (x' := m) hx hm hy]
    exact hmy

private theorem comb_append_plug (b₁ b₂ : Observations X) (T : CompactTree X) :
    (comb (b₁ ++ b₂)).plug T = (comb b₁).plug ((comb b₂).plug T) := by
  induction b₁ with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q,c,d⟩ := z
    simp only [List.cons_append,comb,Spine.plug,ih]

private theorem comb_stem (b : Observations X) (p : ClockLevel) (h : ∀ z ∈ b, z.1 < p) :
    (comb b).stemBefore p := by
  induction b with
  | nil => trivial
  | cons z b ih =>
    obtain ⟨q,c,d⟩ := z
    exact ⟨h _ List.mem_cons_self, ih (fun w hw => h w (List.mem_cons_of_mem _ hw))⟩

end Generic

section Row
variable {P : Parameters} {X : Sample P} {s : History.Word} {B : MixRow X s}

private theorem route_labels (C : MixPanel B) :
    C.R.tree.labels = (↑(marks B.i ++ marks B.j : List (MixName s)) : Multiset (MixName s)) +
      B.root.labels := by
  rw [route_names C.mem, C.fresh]

private theorem tree_labels (C : MixPanel B) (σ : Times) :
    (C.tree σ).labels = (↑(marks B.i ++ marks B.j : List (MixName s)) : Multiset (MixName s)) +
      B.root.labels := by
  simp only [MixPanel.tree, CompactTree.retime_labels]
  exact route_labels C

private theorem inl_root (C : MixPanel B) (y : MixOld s)
    (h : (Sum.inl y : MixName s) ∈ C.R.tree.labels) : (Sum.inl y : MixName s) ∈ B.root.labels := by
  rw [route_labels C, Multiset.mem_add] at h
  rcases h with h | h
  · simp [marks, mark] at h
  · exact h

private theorem root_eq (B : MixRow X s) :
    B.root = (comb (renameObservations (renameObserved (jointInclusion (JointName s.length)))
        (jointPast (X.past s B.x)))).plug
      ((comb (if B.aug then [(B.p, (Sum.inl (Sum.inr false) : MixName s), Sum.inl (Sum.inr true))]
        else [])).plug (scalarPairTree (Sum.inl (mixMoving s false)) (Sum.inl (mixMoving s true)) B.q)) := by
  unfold MixRow.root Sample.mixRoot combTree Spine.pairChart
  cases h : B.aug
  · rfl
  · simp only [↓reduceIte, jointAugment, comb_append_plug]
    rfl

private theorem root_moving (B : MixRow X s) :
    (Sum.inl (mixMoving s false) : MixName s) ∈ B.root.labels := by
  rw [root_eq B]
  cases B.aug <;>
    simp [Spine.plug_labels, Spine.labels, comb, scalarPairTree, CompactTree.labels, forestLabels, CompactTree.twig]

private theorem root_side (hCh : X.Charts) (B : MixRow X s) (hn : B.root.labels.Nodup)
    (o : JointName s.length) (ho : o ∈ mixSide s)
    (hy : (Sum.inl (Sum.inl o) : MixName s) ∈ B.root.labels) :
    B.root.sharedLevel (Sum.inl (Sum.inl o)) (Sum.inl (mixMoving s false)) < B.p := by
  have hlev : ∀ z ∈ renameObservations (renameObserved (jointInclusion (JointName s.length)))
      (jointPast (X.past s B.x)), z.1 < B.p := by
    intro z hz
    simp only [renameObservations, jointPast, List.mem_map, List.mem_ofFn] at hz
    obtain ⟨w, ⟨i, rfl⟩, rfl⟩ := hz
    have hD := hCh.strict s (le_trans (Nat.sub_le _ _) B.hs) B.e B.x B.hx
    have hP := hD.1
    exact (List.pairwise_append.mp hP).2.2 _ (by simp [Sample.times]) _ (by simp [Sample.times, MixRow.p])
  have hsome : o.1.isSome := (Finset.mem_filter.mp ho).2
  rw [root_eq B] at hn hy ⊢
  rw [CompactTree.sharedLevel_symm]
  refine Spine.sharedLevel_cross_lt _ _ B.p (comb_stem _ _ hlev) hn ?_ ?_ hy
  · cases B.aug <;>
      simp [Spine.plug_labels, Spine.labels, comb, scalarPairTree, CompactTree.labels, forestLabels, CompactTree.twig]
  · obtain ⟨o1, o2⟩ := o
    cases o1 with
    | none => simp at hsome
    | some k =>
      cases B.aug <;>
        simp [Spine.plug_labels, Spine.labels, comb, scalarPairTree, CompactTree.labels, forestLabels,
          CompactTree.twig, mixMoving]

private theorem root_aug (B : MixRow X s) (haug : B.aug = true) (hn : B.root.labels.Nodup) :
    B.root.sharedLevel (Sum.inl (Sum.inr false)) (Sum.inl (Sum.inr true)) = B.p := by
  rw [root_eq B] at hn ⊢
  simp only [haug, ↓reduceIte] at hn ⊢
  have hc : (Sum.inl (Sum.inr false) : MixName s) ∈ ((comb [(B.p, (Sum.inl (Sum.inr false) : MixName s),
      Sum.inl (Sum.inr true))]).plug (scalarPairTree (Sum.inl (mixMoving s false))
        (Sum.inl (mixMoving s true)) B.q)).labels := by
    simp [Spine.plug_labels, Spine.labels, comb, scalarPairTree, CompactTree.labels, forestLabels, CompactTree.twig]
  have hd : (Sum.inl (Sum.inr true) : MixName s) ∈ ((comb [(B.p, (Sum.inl (Sum.inr false) : MixName s),
      Sum.inl (Sum.inr true))]).plug (scalarPairTree (Sum.inl (mixMoving s false))
        (Sum.inl (mixMoving s true)) B.q)).labels := by
    simp [Spine.plug_labels, Spine.labels, comb, scalarPairTree, CompactTree.labels, forestLabels, CompactTree.twig]
  rw [Spine.sharedLevel_plug _ _ _ _ hc hd (Spine.omitsOutside_of_plug_nodup _ _ hn hd)]
  simp [comb, Spine.plug, CompactForest.append, CompactTree.sharedLevel, sharedLevelForest,
    CompactTree.labels, forestLabels, CompactTree.twig, scalarPairTree, mixMoving]

private theorem old_level (C : MixPanel B) (σ : Times) (hl : C.live σ) (hV : C.Valid σ)
    {x y : MixName s} (hx : x ∈ B.root.labels) (hy : y ∈ B.root.labels) :
    (C.tree σ).sharedLevel x y = B.root.sharedLevel x y := by
  have hlab := tree_labels C σ
  have hnd := hV.unique
  rw [hlab, Multiset.nodup_add] at hnd
  let old : MixName s → Prop := fun z => z ∈ B.root.labels
  have hpr : C.R.tree.trimKeep old = B.root.trimKeep old := by
    refine route_prune (fun z hz => ?_) C.mem
    have hz1 : z.1 ∈ C.slots.map Prod.fst := List.mem_map_of_mem hz
    rw [C.fresh] at hz1
    exact Multiset.disjoint_left.mp hnd.2.2 (Multiset.mem_coe.mpr hz1)
  have hrt : B.root.trimKeep old = some B.root := by
    refine CompactTree.trimKeep_all_reduced old B.root ?_ (fun z hz => hz)
    unfold MixRow.root Sample.mixRoot
    exact comb_reduced _ _ _ _
  have hfix : B.root.retimeClocks σ = B.root :=
    CompactTree.retime_eq_of_fixed σ _ (fun q hq =>
      hl.1.1 q (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)))
  have htr : (C.tree σ).trimKeep old = some B.root := by
    show (C.R.tree.retimeClocks σ).trimKeep old = _
    rw [CompactTree.retime_trim, hpr, hrt, Option.map_some, hfix]
  have hxT : x ∈ (C.tree σ).labels := by rw [hlab]; exact Multiset.mem_add.mpr (Or.inr hx)
  have hyT : y ∈ (C.tree σ).labels := by rw [hlab]; exact Multiset.mem_add.mpr (Or.inr hy)
  exact (CompactTree.trim_pair_geometry old _ B.root hV.strict.2 hx hy
    (by convert Multiset.count_eq_one_of_mem hV.unique hxT)
    (by convert Multiset.count_eq_one_of_mem hV.unique hyT) htr).2

private theorem pivot_window (C : MixPanel B) (hpiv : C.pivot ∈ C.R.freeSlots)
    (hroot : C.pivot ∉ B.root.forkNodes) :
    C.R.tree.windowForks {C.pivot} = C.pivot ::ₘ 0 := by
  have hnd := freeSlots_unique C.unused C.mem
  rw [window_filter, route_clocks C.mem]
  have h1 : Multiset.count C.pivot (↑C.R.freeSlots : Multiset ClockLevel) = 1 :=
    Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr hnd) (Multiset.mem_coe.mpr hpiv)
  have h0 : Multiset.count C.pivot (B.root.windowForks Set.univ) = 0 :=
    Multiset.count_eq_zero.mpr (fun h => hroot ((CompactTree.mem_windowForks _ _ _).mp h).2)
  ext a
  by_cases ha : a = C.pivot
  · subst ha
    simpa [h0] using h1
  · simp [ha]

end Row

public theorem MixedSelect : SKSharp.Low.MixedSelectStatement := by
  intro P c X hCh hPD hRead hReach s B C hpiv τ

  obtain ⟨zu, hzu, hzu2⟩ := List.mem_map.mp ((freeSlots_sub C.mem).subset hpiv)
  have hroot_u : C.pivot ∉ B.root.forkNodes := hzu2 ▸ (C.unused.2 zu hzu).2
  have hu1 : C.pivot < 1 := lt_of_le_of_ne C.pivot.2.2 (fun h => C.top (by
    rw [← h, ← hzu2]; exact List.mem_map_of_mem hzu))
  obtain ⟨S, cs, hTree, hS, hC⟩ :=
    C.R.tree.windowFork_unique_spine {C.pivot} C.pivot (pivot_window C hpiv hroot_u)
  have hSx := S.excludesClock_of_avoidsWindow {C.pivot} C.pivot rfl hS
  have hFr : ∀ z, C.tree (Function.update τ C.pivot z) =
      (S.retimeClocks τ).plug (.fork z (cs.retimeClocks τ)) := by
    intro z
    have hg (r : ClockLevel) (hr : r ∉ ({C.pivot} : Set ClockLevel)) :
        Function.update τ C.pivot z r = τ r :=
      Function.update_of_ne (show r ≠ C.pivot by simpa only [Set.mem_singleton_iff] using hr) z τ
    show C.R.tree.retimeClocks _ = _
    rw [hTree, Spine.retime_plug, S.retime_congr_of_avoidsWindow _ τ hg hS]
    change (S.retimeClocks τ).plug (.fork (Function.update τ C.pivot z C.pivot)
      (cs.retimeClocks (Function.update τ C.pivot z))) = _
    rw [Function.update_self, CompactForest.retime_congr_of_window_empty _ τ hg cs hC]
  have hcsl : forestLabels (cs.retimeClocks τ) = forestLabels cs := CompactForest.retime_labels τ cs
  have hcsT : ∀ x, x ∈ forestLabels cs → x ∈ C.R.tree.labels := fun x hx =>
    hTree ▸ S.mem_plug (.fork C.pivot cs) hx
  have hmi : ∀ b, mark B.i b ∈ forestLabels cs := by
    have hm (b : Bool) : mark B.i b ∈ C.R.tree.labels := by
      rw [route_labels C]
      exact Multiset.mem_add.mpr (Or.inl (by cases b <;> simp [marks]))
    have hsl : (S.plug (.fork C.pivot cs)).sharedLevel (mark B.i false) (mark B.i true) = C.pivot := by
      rw [← hTree]; rfl
    have h := S.mem_of_sharedLevel_excluded (.fork C.pivot cs) C.pivot hu1 hSx _ _
      (hTree ▸ hm false) (hTree ▸ hm true) hsl
    intro b; cases b
    · exact h.1
    · exact h.2

  have key : ∀ z, B.p < z → C.live (Function.update τ C.pivot z) →
      (∀ x ∈ forestLabels cs, B.p ≤ (C.tree (Function.update τ C.pivot z)).sharedLevel x
        (.inl (mixMoving s false))) ∧
      (∀ o ∈ mixSide s, (Sum.inl (Sum.inl o) : MixName s) ∉ forestLabels cs) ∧
      ¬(B.current false ∈ forestLabels cs ∧ B.current true ∈ forestLabels cs) := by
    intro z hz hl
    have hV := (hPD s B C).2.2.2 _ hl
    have ho := hV.strict.2
    have hn := hV.unique
    have hrn : B.root.labels.Nodup := by
      have h := hn
      rw [tree_labels C, Multiset.nodup_add] at h
      exact h.2.1
    rw [hFr] at ho hn
    have hthr : ∀ x ∈ forestLabels cs, B.p ≤ (C.tree (Function.update τ C.pivot z)).sharedLevel x
        (.inl (mixMoving s false)) := by
      intro x hx
      obtain ⟨b, hb⟩ := hReach s B C _ hl
      have hb' : B.p ≤ (C.tree (Function.update τ C.pivot z)).sharedLevel (mark B.i b)
          (.inl (mixMoving s false)) := hb
      rw [hFr] at hb' ⊢
      exact sub_through _ z B.p _ ho hn hz.le (hcsl ▸ hx) (hcsl ▸ hmi b) hb'
    refine ⟨hthr, ?_, ?_⟩
    · intro o ho' hin
      have hy := inl_root C _ (hcsT _ hin)
      have h1 := hthr _ hin
      rw [old_level C _ hl hV hy (root_moving B)] at h1
      exact (root_side hCh B hrn o ho' hy).not_ge h1
    · rintro ⟨h0, h1⟩
      have hge : z ≤ (C.tree (Function.update τ C.pivot z)).sharedLevel (B.current false)
          (B.current true) := by
        rw [hFr]; exact sub_ge _ z _ ho hn (hcsl ▸ h0) (hcsl ▸ h1)
      cases haug : B.aug
      · have hst := hV.stamp
        have htime := B.time
        simp only [haug, Bool.false_eq_true, ↓reduceIte] at htime
        simp only [MixRow.current, haug, Bool.false_eq_true, ↓reduceIte] at hge
        rw [hst, htime] at hge
        exact (lt_irrefl _ (hz.trans_le hge))
      · simp only [MixRow.current, haug, ↓reduceIte] at hge h0
        have hc := inl_root C _ (hcsT _ h0)
        have hd : (Sum.inl (Sum.inr true) : MixName s) ∈ B.root.labels := by
          simp only [MixRow.current, haug, ↓reduceIte] at h1
          exact inl_root C _ (hcsT _ h1)
        rw [old_level C _ hl hV hc hd, root_aug B haug hrn] at hge
        exact (lt_irrefl _ (hz.trans_le hge))
  by_cases hex : ∃ z, B.p < z ∧ C.live (Function.update τ C.pivot z)
  swap
  · refine ⟨mark B.i false, .leaf 0, ?_⟩
    intro z hz
    dsimp only
    intro hl
    exact absurd ⟨z, hz, hl⟩ hex
  obtain ⟨z0, hz0, hl0⟩ := hex
  obtain ⟨hthr0, hside0, hcur0⟩ := key z0 hz0 hl0
  obtain ⟨n, B', hB'⟩ := (cs.retimeClocks τ).exists_indexedForest
  have hlabF : ∀ x, x ∈ forestLabels (indexedForest B') ↔ x ∈ forestLabels cs := by
    intro x; rw [hB', hcsl]
  have hNd : (forestLabels (indexedForest B')).Nodup := by
    have h := ((hPD s B C).2.2.2 _ hl0).unique
    rw [hFr, Spine.plug_labels, Multiset.nodup_add] at h
    rw [hB']; exact h.2.1
  let keep0 : MixName s → Prop := fun x =>
    (∃ b, x = B.current b) ∨ ∃ o ∈ mixSide s, x = Sum.inl (Sum.inl o)
  have hcur : ∀ x, keep0 x → x ∈ forestLabels cs → ∃ b, x = B.current b := by
    rintro x (h | ⟨o, ho, rfl⟩) hx
    · exact h
    · exact absurd hx (hside0 o ho)
  have hUnique : ∀ i j : Fin n, (∃ x ∈ (B' i).labels, keep0 x) →
      (∃ x ∈ (B' j).labels, keep0 x) → i = j := by
    rintro i j ⟨x, hx, hkx⟩ ⟨y, hy, hky⟩
    have hxF : x ∈ forestLabels cs := (hlabF x).mp ((mem_indexedForest_labels B' x).mpr ⟨i, hx⟩)
    have hyF : y ∈ forestLabels cs := (hlabF y).mp ((mem_indexedForest_labels B' y).mpr ⟨j, hy⟩)
    obtain ⟨b1, rfl⟩ := hcur x hkx hxF
    obtain ⟨b2, rfl⟩ := hcur _ hky hyF
    by_cases hb : b1 = b2
    · subst hb; exact Cubic.unique_child_index B' hNd hx hy
    · exfalso
      cases b1 <;> cases b2
      · exact hb rfl
      · exact hcur0 ⟨hxF, hyF⟩
      · exact hcur0 ⟨hyF, hxF⟩
      · exact hb rfl
  have hx₀ : mark B.i false ∈ forestLabels (indexedForest B') := (hlabF _).mpr (hmi false)
  obtain ⟨j, a, ha, hNo⟩ := indexed_single_anchor B' keep0 hNd hUnique _ hx₀
  have hNo' : ∀ k, k ≠ j → ∀ x ∈ (B' k).labels, ¬ B.keep a x := by
    intro k hk x hx h
    apply hNo k hk x hx
    rcases h with h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  obtain ⟨V, hV⟩ := Sites.keep_member (B.keep a) a (Or.inl rfl) (B' j) ha
  have hfork : ∀ z, (CompactTree.fork z (cs.retimeClocks τ)).trimKeep (B.keep a) = some V := by
    intro z
    rw [← hB', CompactTree.trimKeep, indexedForest_trim_one B' j _ V hV hNo']
  have haF : a ∈ forestLabels cs := (hlabF a).mp ((mem_indexedForest_labels B' a).mpr ⟨j, ha⟩)
  refine ⟨a, ((S.retimeClocks τ).trimSide (B.keep a)).plug V, ?_⟩
  intro z hz
  dsimp only
  intro hl
  obtain ⟨hthr, -, -⟩ := key z hz hl
  have hVal := (hPD s B C).2.2.2 _ hl
  have ho := hVal.strict.2
  have hn := hVal.unique
  rw [hFr] at ho hn
  have haT : a ∈ (C.tree (Function.update τ C.pivot z)).labels := by
    rw [hFr]
    exact Spine.mem_plug _ (.fork z (cs.retimeClocks τ))
      (show a ∈ forestLabels (cs.retimeClocks τ) from hcsl ▸ haF)
  obtain ⟨Fc, hFc, -⟩ := CompactTree.focus_of_nodup a _ hVal.unique haT
  have hsplit : B.z (C.tree (Function.update τ C.pivot z)) = z := by
    rw [hVal.split, Function.update_self]
  refine ⟨⟨hl, a, Fc.stem, Fc.terminal, hFc, hthr a haF⟩, ⟨?_, ?_⟩, rfl, ?_⟩
  · rw [hsplit]; exact hz
  · rw [hsplit, hFr]
    exact sub_ge _ z _ ho hn (hcsl ▸ haF) (hcsl ▸ hmi false)
  · rw [hFr]
    exact Spine.trim_side_plug _ _ _ V (hfork z)

end SKSharp.Lower.Proofs
