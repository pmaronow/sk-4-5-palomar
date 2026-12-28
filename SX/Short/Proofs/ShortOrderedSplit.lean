module
public import SX.Short.Statements.OrderedZero

namespace SKSharp.Short.Proofs

open SKSharp
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Heat.Cubic
open SKSharp.Heat.MarkedNames SKSharp.UpperFlank SKSharp.Thermal
open scoped Classical

noncomputable section

private def halfLvl (x : ClockLevel) : ClockLevel :=
  ⟨(x.1 + 1) / 2, Set.mem_Icc.mpr ⟨by linarith [(Set.mem_Icc.mp x.2).1],
    by linarith [(Set.mem_Icc.mp x.2).2]⟩⟩

private theorem halfLvl_gt (lo : ClockLevel) (h : lo.1 < 1) : lo < halfLvl lo := by
  apply Subtype.coe_lt_coe.mp
  show lo.1 < (lo.1 + 1) / 2
  linarith

private theorem halfLvl_lt_one (lo : ClockLevel) (h : lo.1 < 1) : (halfLvl lo).1 < 1 := by
  show (lo.1 + 1) / 2 < 1
  linarith

private theorem wf_fork {X : Type} (p : ClockLevel) (cs : CompactForest X) :
    (CompactTree.fork p cs).windowForks Set.univ = p ::ₘ cs.windowForks Set.univ := by
  simp [CompactTree.windowForks]

private theorem mem_wf_cons {X : Type} (t : CompactTree X) (ts : CompactForest X) (v : ClockLevel) :
    v ∈ (CompactForest.cons t ts).windowForks Set.univ ↔
      v ∈ t.windowForks Set.univ ∨ v ∈ ts.windowForks Set.univ := by
  simp only [CompactForest.windowForks, Multiset.mem_add]

private theorem nd_fork {X : Type} (p : ClockLevel) (cs : CompactForest X) :
    ((CompactTree.fork p cs).windowForks Set.univ).Nodup ↔
      p ∉ cs.windowForks Set.univ ∧ (cs.windowForks Set.univ).Nodup := by
  rw [wf_fork, Multiset.nodup_cons]

private theorem nd_cons {X : Type} (t : CompactTree X) (ts : CompactForest X) :
    ((CompactForest.cons t ts).windowForks Set.univ).Nodup ↔
      (t.windowForks Set.univ).Nodup ∧ (ts.windowForks Set.univ).Nodup ∧
        Disjoint (t.windowForks Set.univ) (ts.windowForks Set.univ) := by
  show (t.windowForks Set.univ + ts.windowForks Set.univ).Nodup ↔ _
  rw [Multiset.nodup_add]

mutual
  private def labT {X : Type} (lo : ClockLevel) : CompactTree X → ClockLevel → ClockLevel
    | .leaf _ => fun _ => 0
    | .fork p cs => fun v => if v = p then halfLvl lo else labF (halfLvl lo) cs v
  private def labF {X : Type} (lo : ClockLevel) : CompactForest X → ClockLevel → ClockLevel
    | .nil => fun _ => 0
    | .cons t ts => fun v =>
        if v ∈ t.windowForks Set.univ then labT lo t v else labF lo ts v
end

private theorem labT_fork {X : Type} (lo p : ClockLevel) (cs : CompactForest X) :
    labT lo (CompactTree.fork p cs) p = halfLvl lo := by
  simp [labT]

private theorem labT_ne {X : Type} (lo p v : ClockLevel) (cs : CompactForest X) (h : v ≠ p) :
    labT lo (CompactTree.fork p cs) v = labF (halfLvl lo) cs v := by
  simp [labT, h]

private theorem labF_mem {X : Type} (lo : ClockLevel) (t : CompactTree X) (ts : CompactForest X)
    (v : ClockLevel) (h : v ∈ t.windowForks Set.univ) :
    labF lo (CompactForest.cons t ts) v = labT lo t v := by
  simp [labF, h]

private theorem labF_nmem {X : Type} (lo : ClockLevel) (t : CompactTree X) (ts : CompactForest X)
    (v : ClockLevel) (h : v ∉ t.windowForks Set.univ) :
    labF lo (CompactForest.cons t ts) v = labF lo ts v := by
  simp [labF, h]

private theorem labF_default {X : Type} (lo v : ClockLevel) :
    ∀ cs : CompactForest X, v ∉ cs.windowForks Set.univ → labF lo cs v = 0
  | .nil, _ => rfl
  | .cons t ts, h => by
    have h1 : v ∉ t.windowForks Set.univ := fun e => h ((mem_wf_cons t ts v).mpr (Or.inl e))
    have h2 : v ∉ ts.windowForks Set.univ := fun e => h ((mem_wf_cons t ts v).mpr (Or.inr e))
    rw [labF_nmem lo t ts v h1]
    exact labF_default lo v ts h2

private theorem labT_default {X : Type} (lo v : ClockLevel) :
    ∀ T : CompactTree X, v ∉ T.windowForks Set.univ → labT lo T v = 0
  | .leaf _, _ => rfl
  | .fork p cs, h => by
    have hp : v ≠ p := fun e => h (by rw [wf_fork, e]; exact Multiset.mem_cons_self _ _)
    have hc : v ∉ cs.windowForks Set.univ := fun e =>
      h (by rw [wf_fork]; exact Multiset.mem_cons_of_mem e)
    rw [labT_ne lo p v cs hp]
    exact labF_default _ v cs hc

mutual
  private theorem cong_tree {X : Type} (σ σ' : ClockLevel → ClockLevel) :
      ∀ T : CompactTree X, (∀ v ∈ T.windowForks Set.univ, σ v = σ' v) →
        T.retimeClocks σ = T.retimeClocks σ'
    | .leaf _, _ => rfl
    | .fork p cs, h => by
      have hp : σ p = σ' p := h p (by rw [wf_fork]; exact Multiset.mem_cons_self _ _)
      have hc := cong_forest σ σ' cs
        (fun v hv => h v (by rw [wf_fork]; exact Multiset.mem_cons_of_mem hv))
      show CompactTree.fork (σ p) (cs.retimeClocks σ) = CompactTree.fork (σ' p) (cs.retimeClocks σ')
      rw [hp, hc]
  private theorem cong_forest {X : Type} (σ σ' : ClockLevel → ClockLevel) :
      ∀ cs : CompactForest X, (∀ v ∈ cs.windowForks Set.univ, σ v = σ' v) →
        cs.retimeClocks σ = cs.retimeClocks σ'
    | .nil, _ => rfl
    | .cons t ts, h => by
      have ht := cong_tree σ σ' t (fun v hv => h v ((mem_wf_cons t ts v).mpr (Or.inl hv)))
      have hs := cong_forest σ σ' ts (fun v hv => h v ((mem_wf_cons t ts v).mpr (Or.inr hv)))
      show CompactForest.cons (t.retimeClocks σ) (ts.retimeClocks σ) =
        CompactForest.cons (t.retimeClocks σ') (ts.retimeClocks σ')
      rw [ht, hs]
end

private theorem root_label {X : Type} (lo : ClockLevel) (t : CompactTree X) (q : ClockLevel)
    (cs' : CompactForest X) (h : t.retimeClocks (labT lo t) = CompactTree.fork q cs') :
    q = halfLvl lo := by
  cases t with
  | leaf A => simp [CompactTree.retimeClocks] at h
  | fork q0 cs0 =>
    have h' : CompactTree.fork (labT lo (CompactTree.fork q0 cs0) q0)
        (cs0.retimeClocks (labT lo (CompactTree.fork q0 cs0))) = CompactTree.fork q cs' := h
    rw [labT_fork] at h'
    exact (CompactTree.fork.inj h').1.symm

mutual
  private theorem ord_tree {X : Type} (lo : ClockLevel) (hlo : lo.1 < 1) :
      ∀ T : CompactTree X, (T.windowForks Set.univ).Nodup →
        (T.retimeClocks (labT lo T)).orderedForks
    | .leaf _, _ => by simp [CompactTree.retimeClocks, CompactTree.orderedForks]
    | .fork p cs, hn => by
      obtain ⟨hp, hcs⟩ := (nd_fork p cs).mp hn
      have hc : cs.retimeClocks (labT lo (CompactTree.fork p cs)) =
          cs.retimeClocks (labF (halfLvl lo) cs) :=
        cong_forest _ _ cs (fun v hv => labT_ne lo p v cs (fun e => hp (by rw [← e]; exact hv)))
      have hr : (CompactTree.fork p cs).retimeClocks (labT lo (CompactTree.fork p cs)) =
          CompactTree.fork (halfLvl lo) (cs.retimeClocks (labF (halfLvl lo) cs)) := by
        show CompactTree.fork (labT lo (CompactTree.fork p cs) p)
          (cs.retimeClocks (labT lo (CompactTree.fork p cs))) = _
        rw [labT_fork, hc]
      rw [hr]
      exact ord_forest (halfLvl lo) (halfLvl_lt_one lo hlo) cs hcs
  private theorem ord_forest {X : Type} (lo : ClockLevel) (hlo : lo.1 < 1) :
      ∀ cs : CompactForest X, (cs.windowForks Set.univ).Nodup →
        CompactTree.orderedForest lo (cs.retimeClocks (labF lo cs))
    | .nil, _ => by simp [CompactForest.retimeClocks, CompactTree.orderedForest]
    | .cons t ts, hn => by
      obtain ⟨hnt, hnts, hdis⟩ := (nd_cons t ts).mp hn
      have hc1 : t.retimeClocks (labF lo (CompactForest.cons t ts)) = t.retimeClocks (labT lo t) :=
        cong_tree _ _ t (fun v hv => labF_mem lo t ts v hv)
      have hc2 : ts.retimeClocks (labF lo (CompactForest.cons t ts)) =
          ts.retimeClocks (labF lo ts) :=
        cong_forest _ _ ts (fun v hv => labF_nmem lo t ts v (fun e => Multiset.disjoint_left.mp hdis e hv))
      show CompactTree.orderedForest lo
        (CompactForest.cons (t.retimeClocks (labF lo (CompactForest.cons t ts)))
          (ts.retimeClocks (labF lo (CompactForest.cons t ts))))
      rw [hc1, hc2]
      unfold CompactTree.orderedForest
      refine ⟨?_, ord_tree lo hlo t hnt, ord_forest lo hlo ts hnts⟩
      intro q cs' hq
      rw [root_label lo t q cs' hq]
      exact halfLvl_gt lo hlo
end

private theorem strict_label {X : Type} (T : CompactTree X) (hn : (T.windowForks Set.univ).Nodup)
    (h0 : (0 : ClockLevel) ∉ T.windowForks Set.univ) :
    StrictAt (labT (0 : ClockLevel) T 0) (T.retimeClocks (labT (0 : ClockLevel) T)) := by
  have hz : (0 : ClockLevel).1 < 1 := by
    show (0 : ℝ) < 1
    norm_num
  rw [labT_default (0 : ClockLevel) 0 T h0]
  unfold StrictAt
  refine ⟨?_, ord_tree 0 hz T hn⟩
  unfold SKSharp.Heat.Sites.Before
  intro p cs hp
  rw [root_label 0 T p cs hp]
  exact halfLvl_gt 0 hz

private theorem outer_free_or_fork {X : Type} {S : Spine X} {k : ℕ} {T : Fin k → CompactTree X}
    {R : Route X} {l : List (X × ClockLevel)} {x y : X} {P : ClockLevel} {bs : Observations X}
    (hR : R ∈ routes 0 l (combTree x y P bs))
    (hf : Frame R.tree P (combTree x y P bs) x y S T)
    {q : ClockLevel} (hq : q ∈ outerSlots S) :
    q ∈ R.freeSlots ∨ q ∈ bs.map Prod.fst := by
  have hw : R.tree.windowForks Set.univ =
      outerSlots S + (CompactTree.fork P (indexedForest T)).windowForks Set.univ := by
    rw [hf.plug, plug_slots]
  have hfork : q ∈ R.tree.forkNodes := by
    have h1 : q ∈ R.tree.windowForks Set.univ := by
      rw [hw]
      exact Multiset.mem_add.mpr (Or.inl hq)
    exact ((CompactTree.mem_windowForks Set.univ q R.tree).mp h1).2
  have hne : q ≠ P := by
    intro hqP
    rw [hqP] at hq
    have hnd := hf.levels
    rw [hw, Multiset.nodup_add] at hnd
    have hP : P ∈ (CompactTree.fork P (indexedForest T)).windowForks Set.univ :=
      (CompactTree.mem_windowForks Set.univ P _).mpr ⟨Set.mem_univ _, by simp [CompactTree.forkNodes]⟩
    exact Multiset.disjoint_left.mp hnd.2.2 hq hP
  rcases (route_has_slot hR q).mp hfork with h | h
  · exact Or.inl h
  · exact Or.inr (((comb_forks q).mp h).resolve_right hne)

private theorem jointPast_fst (q w : ClockLevel) (hw : w ∈ (SKSharp.jointPast ![q]).map Prod.fst) :
    w = q := by
  simpa [SKSharp.jointPast] using hw

public theorem ShortOrderedSplit : SKSharp.ShortOrderedSplitStatement := by
  intro e
  unfold SKSharp.ShortOrderedFour.split
  intro R hord
  unfold SKSharp.ShortOrderedFour.ordinary at hord
  obtain ⟨hR, hact, -⟩ := hord
  have hR' : R ∈ routes (0 : ClockLevel) e.c.slots
      (historyTree (none, false) (none, true) e.c.p (SKSharp.jointPast ![e.c.q])) := hR
  have hd : ((historyTree (none, false) (none, true) e.c.p
      (SKSharp.jointPast ![e.c.q])).windowForks Set.univ).Nodup := by
    rw [comb_clocks, Multiset.add_comm, Multiset.cons_add, zero_add]
    exact e.c.panel.unique
  have hn : (R.tree.windowForks Set.univ).Nodup := route_unique_clocks e.c.panel.fresh hR' hd
  have h0 : (0 : ClockLevel) ∉ R.tree.windowForks Set.univ := by
    intro h
    have h' := ((CompactTree.mem_windowForks Set.univ 0 R.tree).mp h).2
    rcases (route_has_slot hR' 0).mp h' with hf | hb
    · obtain ⟨z, hz, hzq⟩ := List.mem_map.mp ((freeSlots_sub hR').subset hf)
      exact (e.c.panel.fresh.2 z hz).1 hzq
    · exact e.c.panel.root hb
  obtain ⟨S, k, T, hF⟩ := e.c.panel.frame (σ := labT (0 : ClockLevel) R.tree) hR'
    (strict_label R.tree hn h0)
  have hO := hact
  rw [e.pool] at hO
  have hN := e.c.panel.route_labels hR'
  rw [e.pool] at hN
  refine ⟨⟨k, S, T, hF⟩, ?_⟩
  by_cases hu : ∃ r s, TwoUsed T markLeft markRight e.i e.j r s
  · obtain ⟨r, s, hu⟩ := hu
    rcases pair_slots_classify hN hO hF hu with hB | ⟨x, hx, hI⟩ | ⟨y, hI, hy⟩ | ⟨x, y, hx, hy⟩
    · refine Or.inr (Or.inl ?_)
      unfold SKSharp.ShortOrderedFour.Fork.both
      exact ⟨r, s, hB⟩
    · refine Or.inr (Or.inr (Or.inl ?_))
      unfold SKSharp.ShortOrderedFour.Fork.either
      exact ⟨r, s, hu.diff, Or.inl ⟨x, hx, hI⟩⟩
    · refine Or.inr (Or.inr (Or.inl ?_))
      unfold SKSharp.ShortOrderedFour.Fork.either
      exact ⟨r, s, hu.diff, Or.inr ⟨y, hI, hy⟩⟩
    · have key : ∀ z ∈ S.labels, exteriorDeparture 0 S z = e.c.q ∨
          exteriorDeparture 0 S z ∈ R.freeSlots := by
        intro z hz
        rcases outer_free_or_fork hR' hF (exteriorDeparture_mem_outer S 0 z hz) with h | h
        · exact Or.inr h
        · exact Or.inl (jointPast_fst _ _ h)
      by_cases hxy : exteriorDeparture 0 S x = exteriorDeparture 0 S y
      · by_cases ho : exteriorDeparture 0 S x = e.c.q
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
          unfold SKSharp.ShortOrderedFour.Fork.old SKSharp.ShortOrderedFour.Fork.earlier
          exact ⟨r, s, hu.diff, x, y, hx, hy, ho, hxy.symm.trans ho⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
          unfold SKSharp.ShortOrderedFour.Fork.shared SKSharp.ShortOrderedFour.Fork.earlier
          exact ⟨r, s, hu.diff, x, y, hx, hy, hxy, (key x hx.exterior).resolve_left ho⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        unfold SKSharp.ShortOrderedFour.Fork.separate SKSharp.ShortOrderedFour.Fork.earlier
        exact ⟨r, s, hu.diff, x, y, hx, hy, hxy⟩
  · refine Or.inl ?_
    unfold SKSharp.ShortOrderedFour.Fork.single
    exact hu

end

end SKSharp.Short.Proofs
