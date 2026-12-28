module
public import SX.Short.Statements.ShiftFrame

namespace SKSharp.Short.Proofs

open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Heat.Cubic SKSharp.Heat.MarkedNames

set_option maxHeartbeats 1000000

mutual
  private theorem shortU11_below_not_fork {X : Type} (q : ClockLevel) (c : X) (P : Prop)
      (T : CompactTree X) : q ∉ T.forkNodes → Below q c P T := by
    cases T with
    | leaf A => intro _; trivial
    | fork r cs =>
      intro hq
      have hq' : q ≠ r ∧ q ∉ CompactTree.forestForkNodes cs := by
        simp only [CompactTree.forkNodes, Finset.mem_insert, not_or] at hq
        exact hq
      exact ⟨fun he => (hq'.1 he.symm).elim, shortU11_below_not_forest q c P cs hq'.2⟩
  termination_by structural T

  private theorem shortU11_below_not_forest {X : Type} (q : ClockLevel) (c : X) (P : Prop)
      (cs : CompactForest X) : q ∉ CompactTree.forestForkNodes cs → BelowForest q c P cs := by
    cases cs with
    | nil => intro _; trivial
    | cons T ts =>
      intro hq
      have hq' : q ∉ T.forkNodes ∧ q ∉ CompactTree.forestForkNodes ts := by
        simp only [CompactTree.forestForkNodes, Finset.mem_union, not_or] at hq
        exact hq
      exact ⟨shortU11_below_not_fork q c P T hq'.1, shortU11_below_not_forest q c P ts hq'.2⟩
  termination_by structural cs
end

private theorem shortU11_below_child {X : Type} {p q : ClockLevel} {c : X} {cs : CompactForest X}
    (h : Below q c True (CompactTree.fork p cs)) : BelowForest q c True cs :=
  (show (p = q → (c ∈ CompactTree.forestLabels cs ↔ True)) ∧ BelowForest q c True cs from h).2

mutual

  private theorem shortU11_mem_tree {X : Type} (q : ClockLevel) (c : X) (T : CompactTree X) :
      Below q c True T → q ∈ T.forkNodes → c ∈ T.labels := by
    cases T with
    | leaf A => intro _ hq; simp [CompactTree.forkNodes] at hq
    | fork r cs =>
      intro hb hq
      have hb' : (r = q → (c ∈ CompactTree.forestLabels cs ↔ True)) ∧ BelowForest q c True cs := hb
      simp only [CompactTree.forkNodes, Finset.mem_insert] at hq
      rcases hq with hq | hq
      · exact (hb'.1 hq.symm).mpr trivial
      · exact shortU11_mem_forest q c cs hb'.2 hq
  termination_by structural T

  private theorem shortU11_mem_forest {X : Type} (q : ClockLevel) (c : X) (cs : CompactForest X) :
      BelowForest q c True cs → q ∈ CompactTree.forestForkNodes cs →
        c ∈ CompactTree.forestLabels cs := by
    cases cs with
    | nil => intro _ hq; simp [CompactTree.forestForkNodes] at hq
    | cons T ts =>
      intro hb hq
      have hb' : Below q c True T ∧ BelowForest q c True ts := hb
      simp only [CompactTree.forestForkNodes, Finset.mem_union] at hq
      rcases hq with hq | hq
      · exact Multiset.mem_add.mpr (Or.inl (shortU11_mem_tree q c T hb'.1 hq))
      · exact Multiset.mem_add.mpr (Or.inr (shortU11_mem_forest q c ts hb'.2 hq))
  termination_by structural cs
end

private theorem shortU11_comb_below {X : Type} (x y : X) (p : ClockLevel) (bs : Observations X) :
    (p :: bs.map Prod.fst).Nodup → ∀ z ∈ bs, Below z.1 z.2.1 True (combTree x y p bs) := by
  induction bs with
  | nil => intro _ z hz; exact absurd hz (List.not_mem_nil)
  | cons w bs ih =>
    intro hnd z hz
    obtain ⟨q, c, d⟩ := w
    have e1 : (p :: q :: bs.map Prod.fst).Nodup := hnd
    have hA := List.nodup_cons.mp e1
    have hB := List.nodup_cons.mp hA.2
    have hpq : p ≠ q := fun h => hA.1 (by simp [h])
    have hpb : p ∉ bs.map Prod.fst := fun h => hA.1 (List.mem_cons_of_mem _ h)
    have hnb : (p :: bs.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hpb, hB.2⟩
    have hqb : q ∉ bs.map Prod.fst := hB.1
    rw [comb_cons]
    rcases List.mem_cons.mp hz with hz0 | hz1
    · subst hz0
      have hvac : Below q c True (combTree x y p bs) := by
        apply shortU11_below_not_fork
        intro hq
        rcases (comb_forks q).mp hq with h1 | h1
        · exact hqb h1
        · exact hpq h1.symm
      refine ⟨fun _ => ?_, ⟨trivial, ⟨trivial, ⟨hvac, trivial⟩⟩⟩⟩
      simp [CompactTree.forestLabels, CompactTree.labels, CompactTree.twig]
    · have hne : z.1 ≠ q := fun h => hqb (by rw [← h]; exact List.mem_map.mpr ⟨z, hz1, rfl⟩)
      have hih := ih hnb z hz1
      exact ⟨fun h => (hne h.symm).elim, ⟨trivial, ⟨trivial, ⟨hih, trivial⟩⟩⟩⟩

private theorem shortU11_comb {X : Type} (x y : X) (p a : ClockLevel) (bs : Observations X)
    (l : List (X × ClockLevel)) {R : Route X}
    (hu : Unused a (combTree x y p bs) l)
    (hr : R ∈ routes a l (combTree x y p bs))
    (hn : (((l.map Prod.fst : List X) : Multiset X) + (combTree x y p bs).labels).Nodup)
    (hd : ((combTree x y p bs).windowForks Set.univ).Nodup)
    (hpb : (p :: bs.map Prod.fst).Nodup)
    (hcx : ∀ z ∈ bs, z.2.1 ≠ x ∧ z.2.1 ≠ y) :
    ∃ (S : Spine X) (n : ℕ) (B : Fin n → CompactTree X),
      Frame R.tree p (combTree x y p bs) x y S B := by
  have hp : p ∈ (combTree x y p bs).forkNodes := (comb_forks p).mpr (Or.inr rfl)
  have hxT : x ∈ (combTree x y p bs).labels := by simp [comb_labels]
  have hcp : p ∉ bs.map Prod.fst := (List.nodup_cons.mp hpb).1
  have h₀ := route_unique_clocks hu hr hd
  have h₁ : R.tree.labels.Nodup := (route_names hr).symm ▸ hn
  have h₂ := unique_slot h₀ ((route_has_slot hr p).mpr (Or.inr hp))
  obtain ⟨S, cs, he, hs, hcs⟩ := R.tree.windowFork_unique_spine {p} p h₂
  obtain ⟨n, B, hB⟩ := cs.exists_indexedForest
  subst cs
  have hext : ∀ w ∈ (combTree x y p bs).labels, w ≠ x → w ≠ y → w ∈ S.labels := by
    intro w hw hwx hwy
    have hb := route_below hu hr hn hp hw (comb_side x y bs p w hwx hwy hcp)
    have hm : w ∈ R.tree.labels := by
      rw [route_names hr]; exact Multiset.mem_add.mpr (Or.inr hw)
    rw [he] at hb hm
    exact hb.exterior S hm
  refine ⟨S, n, B, he, hs, ?_, ?_, ?_, h₁, h₀⟩
  · have h : ∀ q, q ∈ (combTree x y p bs).forkNodes → Below q x True R.tree :=
      fun q hq => route_below hu hr hn hq hxT (comb_current x y bs p q)
    rw [he] at h h₁
    exact sides_avoid _ S ((Below.in_fork S (h p hp)).mpr trivial) h₁ h
  · intro q hq hin
    rcases (comb_forks q).mp hq with hqb | hqp
    · obtain ⟨z, hz, hzq⟩ := List.mem_map.mp hqb
      have hcT : z.2.1 ∈ (combTree x y p bs).labels := by
        rw [comb_labels]
        apply Multiset.mem_add.mpr
        left
        apply Multiset.mem_coe.mpr
        exact List.mem_flatMap.mpr ⟨z, hz, by simp⟩
      have hzF : z.1 ∈ (combTree x y p bs).forkNodes :=
        (comb_forks z.1).mpr (Or.inl (List.mem_map.mpr ⟨z, hz, rfl⟩))
      have hb := route_below hu hr hn hzF hcT (shortU11_comb_below x y p bs hpb z hz)
      rw [he] at hb
      have hbf := shortU11_below_child (Below.plug S hb)
      have hcin := shortU11_mem_forest z.1 z.2.1 _ hbf (by rw [hzq]; exact hin)
      have hnd := h₁
      rw [he, Spine.plug_labels, Multiset.nodup_add] at hnd
      exact Multiset.disjoint_left.mp hnd.2.2 (hext z.2.1 hcT (hcx z hz).1 (hcx z hz).2) hcin
    · rw [hqp] at hin
      have hmem := (CompactForest.mem_windowForks {p} p _).mpr ⟨Set.mem_singleton p, hin⟩
      rw [hcs] at hmem
      exact Multiset.notMem_zero _ hmem
  · intro w hw hwx hwy
    exact hext w hw hwx hwy

private theorem shortU11_frame {h : ℕ} (c : ShortPanel h 2) {R : ShortRoute h}
    (hR : R ∈ c.rs) :
    ∃ (S : Spine (Twig.Label h)) (k : ℕ) (T : Fin k → Twig.Tree h),
      Frame R.tree c.p (jointTree (c.v, c.p)) (Sum.inl (none, false)) (Sum.inl (none, true)) S T := by
  have H := c.valid
  refine shortU11_comb (Sum.inl (none, false)) (Sum.inl (none, true)) c.p 0 (jointPast c.v)
    c.tags H.fresh hR ?_ ?_ H.unique ?_
  · rw [H.label_sum]
    exact (active (Finset.range 2)).nodup
  · rw [comb_clocks, Multiset.add_comm, Multiset.cons_add, zero_add]
    exact H.unique
  · intro z hz
    simp only [jointPast] at hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    simp

public theorem ShortShiftClass : SKSharp.ShortShiftClassStatement := by
  unfold SKSharp.ShortShiftClassStatement
  intro h d R hreg
  obtain ⟨hlive, -⟩ := hreg
  obtain ⟨hmem, hO⟩ := hlive
  obtain ⟨S, k, T, hF⟩ := shortU11_frame d.c hmem
  by_cases hu : ∃ r s, TwoUsed T markLeft markRight d.i d.j r s
  · obtain ⟨r, s, hu⟩ := hu
    have hN : R.tree.labels = (active ({d.i, d.j} : Finset ℕ)).val := by
      rw [← d.pool]
      exact d.c.valid.route_labels hmem
    have hO' : OffPair R.tree d.c.p ({d.i, d.j} : Finset ℕ) := by
      rw [← d.pool]
      exact hO
    rcases pair_slots_classify hN hO' hF hu with hB | ⟨x, hx, hI⟩ | ⟨y, hI, hy⟩ | ⟨x, y, hx, hy⟩
    · exact ⟨⟨k, S, T, hF⟩, Or.inr (Or.inl ⟨r, s, hB⟩)⟩
    · exact ⟨⟨k, S, T, hF⟩, Or.inr (Or.inr (Or.inl ⟨r, s, hu.diff, Or.inl ⟨x, hx, hI⟩⟩))⟩
    · exact ⟨⟨k, S, T, hF⟩, Or.inr (Or.inr (Or.inl ⟨r, s, hu.diff, Or.inr ⟨y, hI, hy⟩⟩))⟩
    · exact ⟨⟨k, S, T, hF⟩, Or.inr (Or.inr (Or.inr ⟨r, s, hu.diff, x, y, hx, hy⟩))⟩
  · exact ⟨⟨k, S, T, hF⟩, Or.inl hu⟩

end SKSharp.Short.Proofs
