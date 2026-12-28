module
public import SX.EarlyLong.Statements.MixedCharts

namespace SKSharp.EarlyLong.Proofs

open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.CompactTree SKSharp.Heat.CompactShape
open scoped Classical

variable {X : Type}

private theorem trees_retime (g : ClockLevel → ClockLevel) (cs : CompactForest X) :
    (cs.retimeClocks g).trees = cs.trees.map (fun T => T.retimeClocks g) := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T ts _ ih => simp [CompactForest.retimeClocks, CompactForest.trees, ih]

private theorem length_retime (g : ClockLevel → ClockLevel) (cs : CompactForest X) :
    (cs.retimeClocks g).length = cs.length := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T ts _ ih => simp [CompactForest.retimeClocks, CompactForest.length, ih]

private theorem slots_retime (g : ClockLevel → ClockLevel) (S : Spine X) :
    (S.retimeClocks g).slots = S.slots.map (fun v => (g v.1, v.2.retimeClocks g)) := by
  induction S with
  | hole => rfl
  | fork p L S R ih =>
    simp only [Spine.retimeClocks, Spine.slots, slotsAt, forestTrees_append, trees_retime, ih,
      List.map_append, List.map_map, Function.comp_def]

mutual
  private theorem reduced_retime_tree (g : ClockLevel → ClockLevel) (T : CompactTree X)
      (h : T.Reduced) : (T.retimeClocks g).Reduced := by
    cases T with
    | leaf A => exact h
    | fork q cs => exact ⟨by rw [length_retime]; exact h.1, reduced_retime_forest g cs h.2⟩
  termination_by structural T

  private theorem reduced_retime_forest (g : ClockLevel → ClockLevel) (cs : CompactForest X)
      (h : ReducedForest cs) : ReducedForest (cs.retimeClocks g) := by
    cases cs with
    | nil => trivial
    | cons T ts => exact ⟨reduced_retime_tree g T h.1, reduced_retime_forest g ts h.2⟩
  termination_by structural cs
end

private theorem slots_reduced (S : Spine X) (T : CompactTree X) (h : (S.plug T).Reduced) :
    ∀ v ∈ S.slots, v.2.Reduced := by
  induction S with
  | hole => intro v hv; simp [Spine.slots] at hv
  | fork p L s R ih =>
    have hF : ReducedForest (L.append (.cons (s.plug T) R)) := h.2
    have hsub : (s.plug T).Reduced := by
      apply CompactForest.reduced_of_mem_trees hF
      rw [forestTrees_append]
      simp [CompactForest.trees]
    intro v hv
    simp only [Spine.slots, slotsAt, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨U, hU, rfl⟩ | hv
    · apply CompactForest.reduced_of_mem_trees hF
      rw [forestTrees_append]
      rw [forestTrees_append] at hU
      simp only [CompactForest.trees, List.mem_append, List.mem_cons] at hU ⊢
      tauto
    · exact ih hsub v hv

private theorem four_val [DecidableEq X] (a b x y : X) (h : FourDistinct a b x y) :
    ({x, y, a, b} : Finset X).val = x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0 := by
  have h1 : x ∉ ({y, a, b} : Finset X) := by simp [h.xy, h.ax.symm, h.bx.symm]
  have h2 : y ∉ ({a, b} : Finset X) := by simp [h.ay.symm, h.by'.symm]
  have h3 : a ∉ ({b} : Finset X) := by simp [h.ab]
  rw [Finset.insert_val_of_notMem h1, Finset.insert_val_of_notMem h2,
    Finset.insert_val_of_notMem h3, Finset.singleton_val]
  rfl

private theorem perm_two_cases {α : Type} (M : List α) {p1 p2 : α} (h : M.Perm [p1, p2]) :
    M = [p1, p2] ∨ M = [p2, p1] := by
  have hlen := h.length_eq
  match M with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [m1, m2] =>
    have hm1 : m1 ∈ [p1, p2] := h.mem_iff.mp (by simp)
    have hm1' : m1 = p1 ∨ m1 = p2 := by simpa using hm1
    rcases hm1' with h1 | h1
    · left
      rw [h1] at h ⊢
      have h' : List.Perm [m2] [p2] := h.cons_inv
      rw [List.singleton_perm_singleton.mp h']
    · right
      rw [h1] at h ⊢
      have h' : List.Perm [p2, m2] [p2, p1] := h.trans (List.Perm.swap p1 p2 []).symm
      have h'' : List.Perm [m2] [p1] := h'.cons_inv
      rw [List.singleton_perm_singleton.mp h'']
  | _ :: _ :: _ :: _ => simp at hlen

private theorem names_swap {r : SKSharp.EL.MixRoute} (f : SKSharp.EL.Four) (h : f.Names r) :
    ({ a := f.b, b := f.a, x := f.x, y := f.y, distinct := f.distinct.swapLocal } :
      SKSharp.EL.Four).Names r := by
  obtain ⟨⟨b0, h1, h2⟩, h3⟩ := h
  exact ⟨⟨!b0, h2, by rw [Bool.not_not]; exact h1⟩, h3⟩

private theorem cell_geom (S : Spine X) (A : Multiset X) (φ : ClockLevel → ClockLevel)
    (hRed : (S.plug (.leaf A)).Reduced) (hO : ((S.plug (.leaf A)).retimeClocks φ).orderedForks) :
    (S.retimeClocks φ).slots.Pairwise (fun v w => v.1 ≤ w.1) ∧
    (∀ v ∈ (S.retimeClocks φ).slots, clockOrdered v.1 (shapeOf v.2).1 (shapeOf v.2).2 ∧ v.2.Reduced) ∧
    Rearranged ((S.plug (.leaf A)).retimeClocks φ) ((ofSlots (S.retimeClocks φ).slots).plug (.leaf A)) := by
  have e : (S.plug (.leaf A)).retimeClocks φ = (S.retimeClocks φ).plug (.leaf A) :=
    Spine.retime_plug φ S (.leaf A)
  have hW : ((S.retimeClocks φ).plug (.leaf A)).Reduced := by
    rw [← e]; exact reduced_retime_tree φ _ hRed
  have hC : clockOrdered 0 (shapeOf ((S.retimeClocks φ).plug (.leaf A))).1
      (shapeOf ((S.retimeClocks φ).plug (.leaf A))).2 := by
    rw [← e]; exact Sites.forward 0 _ (Deletion.from_strict hO)
  obtain ⟨hord, hside, -⟩ := (clockOrdered_plug (S.retimeClocks φ) 0 (.leaf A)).mp hC
  obtain ⟨hpair, hsl⟩ := slot_geometry (S.retimeClocks φ) (.leaf A) 0 hord hside hW
  refine ⟨hpair, fun v hv => ⟨(hsl v hv).2.1, (hsl v hv).2.2⟩, ?_⟩
  rw [e]
  exact rearranged_slots _ _ hW

private theorem pivot_core (S : Spine X) (A : Multiset X) (a b x y : X) (hd : FourDistinct a b x y)
    (q t p z P : ClockLevel) (hA : A = a ::ₘ {x})
    (he : S.slots.Perm [(q, twig y), (t, twig b)])
    (hRed : (S.plug (.leaf A)).Reduced) (hn : (S.plug (.leaf A)).labels.Nodup)
    (φ : ClockLevel → ClockLevel) (hO : ((S.plug (.leaf A)).retimeClocks φ).orderedForks)
    (hsl : (S.plug (.leaf A)).sharedLevel a b = P) (hφ1 : φ 1 = 1) (hP : φ P = p) (hq : φ q = z) :
    Rearranged ((S.plug (.leaf A)).retimeClocks φ)
      ((pivotPairSlots p z b y).plug (.leaf (a ::ₘ {x}))) := by
  subst hA
  obtain ⟨hpair, -, hR⟩ := cell_geom S _ φ hRed hO
  have hW : (S.retimeClocks φ).slots.Perm [(z, twig y), (φ t, twig b)] := by
    rw [slots_retime]
    have h2 := he.map (fun v : NodeSlot X => (φ v.1, v.2.retimeClocks φ))
    simp only [List.map_cons, List.map_nil, CompactTree.retimeTwig] at h2
    rw [hq] at h2
    exact h2
  have hO2 : (S.retimeClocks φ).slots.Perm (orderedTwo (φ t, twig b) (z, twig y)) :=
    hW.trans ((List.Perm.swap (z, twig y) (φ t, twig b) []).symm.trans (orderedTwo_perm _ _))
  have hR1 := rearranged_ofSlots_perm hO2 hpair (orderedTwo_order _ _) (.leaf (a ::ₘ {x}))
  rw [pivotPairSlots_ofSlots] at hR1
  have hR2 := hR.trans hR1
  have hn' : ((S.plug (.leaf (a ::ₘ {x}))).retimeClocks φ).labels.Nodup := by
    rw [CompactTree.retime_labels]; exact hn
  have l1 : ((S.plug (.leaf (a ::ₘ {x}))).retimeClocks φ).sharedLevel a b = φ P := by
    rw [CompactTree.retime_sharedLevel φ hφ1, hsl]
  have l2 : ((S.plug (.leaf (a ::ₘ {x}))).retimeClocks φ).sharedLevel a b = φ t :=
    (hR2.level a b hn').trans (pivotPairSlots_level hd (φ t) z)
  have ht : φ t = p := (l2.symm.trans l1).trans hP
  rw [ht] at hR2
  exact hR2

private theorem branch_core (S : Spine X) (A : Multiset X) (a b x y : X) (hd : FourDistinct a b x y)
    (q u : ClockLevel) (U : CompactTree X) (p z P : ClockLevel) (hA : A = {x})
    (he : S.slots.Perm [(q, twig y), (u, U)]) (hRed : (S.plug (.leaf A)).Reduced)
    (hn : (S.plug (.leaf A)).labels.Nodup) (hl : U.labels = a ::ₘ b ::ₘ 0)
    (hs : ¬U.shareLeaf a b) (φ : ClockLevel → ClockLevel)
    (hO : ((S.plug (.leaf A)).retimeClocks φ).orderedForks)
    (hsl : (S.plug (.leaf A)).sharedLevel a b = P) (hφ1 : φ 1 = 1) (hP : φ P = p) (hq : φ q = z) :
    φ u ≤ p ∧ Rearranged ((S.plug (.leaf A)).retimeClocks φ)
      ((pairBranchSlots p (φ u) z a b y).plug (twig x)) := by
  subst hA
  obtain ⟨hpair, hgeo, hR⟩ := cell_geom S _ φ hRed hO
  have hW : (S.retimeClocks φ).slots.Perm [(z, twig y), (φ u, U.retimeClocks φ)] := by
    rw [slots_retime]
    have h2 := he.map (fun v : NodeSlot X => (φ v.1, v.2.retimeClocks φ))
    simp only [List.map_cons, List.map_nil, CompactTree.retimeTwig] at h2
    rw [hq] at h2
    exact h2
  have hmem : (φ u, U.retimeClocks φ) ∈ (S.retimeClocks φ).slots :=
    hW.mem_iff.mpr (by simp)
  have hU' : (U.retimeClocks φ).Reduced := (hgeo _ hmem).2
  have hl' : (U.retimeClocks φ).labels = a ::ₘ b ::ₘ 0 := by
    rw [CompactTree.retime_labels, hl]
  have hs' : ¬(U.retimeClocks φ).shareLeaf a b :=
    fun h => hs ((CompactTree.retime_shareLeaf φ a b U).mp h)
  have hbin := CompactTree.reduced_binary (U.retimeClocks φ) hU' hd.ab hl' hs'
  have hO2 : (S.retimeClocks φ).slots.Perm
      (orderedTwo (z, twig y) (φ u, U.retimeClocks φ)) := hW.trans (orderedTwo_perm _ _)
  have hR1 := rearranged_ofSlots_perm hO2 hpair (orderedTwo_order _ _) (.leaf {x})
  have hR2 := orderedTwo_rearranged (z, twig y) (φ u) hbin (.leaf {x})
  rw [pairBranchSlots_ofSlots] at hR2
  have hR3 := hR.trans (hR1.trans hR2)
  have hn' : ((S.plug (.leaf {x})).retimeClocks φ).labels.Nodup := by
    rw [CompactTree.retime_labels]; exact hn
  have l1 : ((S.plug (.leaf {x})).retimeClocks φ).sharedLevel a b = φ P := by
    rw [CompactTree.retime_sharedLevel φ hφ1, hsl]
  have l2 : ((S.plug (.leaf {x})).retimeClocks φ).sharedLevel a b =
      (U.retimeClocks φ).sharedLevel a b :=
    (hR3.level a b hn').trans (pairBranchSlots_level hd _ (φ u) z)
  have hτ : (U.retimeClocks φ).sharedLevel a b = p := (l2.symm.trans l1).trans hP
  have hle : φ u ≤ (U.retimeClocks φ).sharedLevel a b :=
    sharedLevel_ge_clock a b (φ u) _ (hgeo _ hmem).1
  rw [hτ] at hle hR3
  exact ⟨hle, hR3⟩

private theorem leaves_core (S : Spine X) (A : Multiset X) (a b x y : X) (hd : FourDistinct a b x y)
    (q t u p z P : ClockLevel) (L R : List (NodeSlot X)) (hA : A = {x})
    (e : S.slots = L ++ (q, twig y) :: R) (hLR : L ++ R = [(t, twig a), (u, twig b)])
    (hRed : (S.plug (.leaf A)).Reduced) (hn : (S.plug (.leaf A)).labels.Nodup)
    (φ : ClockLevel → ClockLevel) (hO : ((S.plug (.leaf A)).retimeClocks φ).orderedForks)
    (hsl : (S.plug (.leaf A)).sharedLevel a b = P) (hφ1 : φ 1 = 1) (hP : φ P = p) (hq : φ q = z) :
    φ t = p ∧ p ≤ φ u ∧
      Rearranged ((S.plug (.leaf A)).retimeClocks φ) ((leafPairSlots p (φ u) z a b y).plug (twig x)) := by
  subst hA
  obtain ⟨hpair, -, hR⟩ := cell_geom S _ φ hRed hO
  have hWs : (S.retimeClocks φ).slots =
      (L ++ (q, twig y) :: R).map (fun v : NodeSlot X => (φ v.1, v.2.retimeClocks φ)) := by
    rw [slots_retime, e]
  have hsub : (L ++ R).Sublist (L ++ (q, twig y) :: R) :=
    (List.Sublist.refl L).append (List.sublist_cons_self _ _)
  have hpair' := hpair
  rw [hWs] at hpair'
  have hPW := List.Pairwise.sublist (hsub.map (fun v : NodeSlot X => (φ v.1, v.2.retimeClocks φ))) hpair'
  rw [hLR] at hPW
  have htu : φ t ≤ φ u := by
    simpa [List.pairwise_cons, CompactTree.retimeTwig] using hPW
  have hW : (S.retimeClocks φ).slots.Perm [(z, twig y), (φ t, twig a), (φ u, twig b)] := by
    rw [hWs]
    have h1 : (L ++ (q, twig y) :: R).Perm ((q, twig y) :: (L ++ R)) := List.perm_middle
    have h2 := h1.map (fun v : NodeSlot X => (φ v.1, v.2.retimeClocks φ))
    rw [hLR] at h2
    simp only [List.map_cons, List.map_nil, CompactTree.retimeTwig] at h2
    rw [hq] at h2
    exact h2
  have hW' := hW.trans (orderedThree_perm _ _ _)
  have hR1 := rearranged_ofSlots_perm hW' hpair
    (orderedThree_order (φ t, twig a) (φ u, twig b) (z, twig y) htu) (.leaf {x})
  rw [leafPairSlots_ofSlots] at hR1
  have hRR := hR.trans hR1
  have hn' : ((S.plug (.leaf {x})).retimeClocks φ).labels.Nodup := by
    rw [CompactTree.retime_labels]; exact hn
  have l1 : ((S.plug (.leaf {x})).retimeClocks φ).sharedLevel a b = φ P := by
    rw [CompactTree.retime_sharedLevel φ hφ1, hsl]
  have l2 : ((S.plug (.leaf {x})).retimeClocks φ).sharedLevel a b = φ t :=
    (hRR.level a b hn').trans (leafPairSlots_level hd (φ t) (φ u) z)
  have ht : φ t = p := (l2.symm.trans l1).trans hP
  rw [ht] at htu hRR
  exact ⟨ht, htu, hRR⟩

public theorem MixedRoles : SKSharp.EL.MixedRolesStatement := by
  intro r T hr ht
  obtain ⟨hRed, hNodup, ⟨f, hfN, hlab, hPC, hnS, hsl⟩, hcell⟩ := ht
  obtain ⟨S, A, hTS, hxA, hyS⟩ := hPC
  subst hTS
  have hd := f.distinct
  have hL : (S.plug (.leaf A)).labels = f.x ::ₘ f.y ::ₘ f.a ::ₘ f.b ::ₘ 0 := by
    rw [hlab]; exact four_val f.a f.b f.x f.y hd
  have hPR := pairRoles S A f.a f.b f.x f.y r.birth hxA hyS hRed (slots_reduced S (.leaf A) hRed) hL hnS
  have hcO : ∀ σ p, r.cell σ p → ((S.plug (.leaf A)).retimeClocks (r.assign σ p)).orderedForks :=
    fun σ p hc => (hcell σ p hc).1
  cases hPR with
  | pivotA t hA he =>
    refine ⟨none, fun σ p hc => ⟨f, hfN, Or.inl ⟨rfl, ?_⟩⟩⟩
    exact pivot_core S A f.a f.b f.x f.y hd r.birth t p (σ r.birth) r.pivot hA he hRed hNodup
      (r.assign σ p) (hcO σ p hc) hsl (hr.top σ p) (hr.stamp σ p) (hr.slot σ p)
  | pivotB t hA he =>
    refine ⟨none, fun σ p hc => ⟨{ a := f.b, b := f.a, x := f.x, y := f.y, distinct := hd.swapLocal },
      names_swap f hfN, Or.inl ⟨rfl, ?_⟩⟩⟩
    have hsl' : (S.plug (.leaf A)).sharedLevel f.b f.a = r.pivot := by
      rw [CompactTree.sharedLevel_comm]; exact hsl
    exact pivot_core S A f.b f.a f.x f.y hd.swapLocal r.birth t p (σ r.birth) r.pivot hA he hRed
      hNodup (r.assign σ p) (hcO σ p hc) hsl' (hr.top σ p) (hr.stamp σ p) (hr.slot σ p)
  | branch u U hA he hU hl hs =>
    refine ⟨some u, fun σ p hc => ?_⟩
    obtain ⟨hle, hR⟩ := branch_core S A f.a f.b f.x f.y hd r.birth u U p (σ r.birth) r.pivot hA he
      hRed hNodup hl hs (r.assign σ p) (hcO σ p hc) hsl (hr.top σ p) (hr.stamp σ p) (hr.slot σ p)
    exact ⟨f, hfN, Or.inr ⟨r.assign σ p u, rfl, Or.inl ⟨hle, hR⟩⟩⟩
  | leaves t u hA he =>
    obtain ⟨L, R, e⟩ := List.append_of_mem hyS
    rw [e] at he
    have h1 := List.perm_middle.symm.trans he
    have h2 : (L ++ R).Perm [(t, twig f.a), (u, twig f.b)] := List.Perm.cons_inv h1
    rcases perm_two_cases (L ++ R) h2 with hLR | hLR
    · refine ⟨some u, fun σ p hc => ⟨f, hfN, Or.inr ⟨r.assign σ p u, rfl, Or.inr ?_⟩⟩⟩
      obtain ⟨-, hle, hR⟩ := leaves_core S A f.a f.b f.x f.y hd r.birth t u p (σ r.birth) r.pivot
        L R hA (by rw [e]) hLR hRed hNodup (r.assign σ p) (hcO σ p hc) hsl (hr.top σ p)
        (hr.stamp σ p) (hr.slot σ p)
      exact ⟨hle, hR⟩
    · refine ⟨some t, fun σ p hc => ⟨SKSharp.EL.Four.mk f.b f.a f.x f.y f.distinct.swapLocal,
        names_swap f hfN, Or.inr ⟨r.assign σ p t, rfl, Or.inr ?_⟩⟩⟩
      have hsl' : (S.plug (.leaf A)).sharedLevel f.b f.a = r.pivot := by
        rw [CompactTree.sharedLevel_comm]; exact hsl
      obtain ⟨-, hle, hR⟩ := leaves_core S A f.b f.a f.x f.y hd.swapLocal r.birth u t p (σ r.birth)
        r.pivot L R hA (by rw [e]) hLR hRed hNodup (r.assign σ p) (hcO σ p hc) hsl' (hr.top σ p)
        (hr.stamp σ p) (hr.slot σ p)
      exact ⟨hle, hR⟩

end SKSharp.EarlyLong.Proofs
