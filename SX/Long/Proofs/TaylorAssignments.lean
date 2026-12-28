module
public import SX.Long.Statements.TaylorCubic

namespace SKSharp.Long.Proofs

open SKSharp.Heat SKSharp.Heat.Placement
open MeasureTheory Set Filter
open scoped Classical

set_option maxHeartbeats 800000

section Retime

variable {Y : Type}

mutual
  private theorem rt_labels (g : ClockLevel → ClockLevel) (T : CompactTree Y) :
      (T.retimeClocks g).labels = T.labels := by
    cases T with
    | leaf A => rfl
    | fork q cs => exact rtf_labels g cs
  termination_by structural T

  private theorem rtf_labels (g : ClockLevel → ClockLevel) (cs : CompactForest Y) :
      CompactTree.forestLabels (cs.retimeClocks g) = CompactTree.forestLabels cs := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      show (t.retimeClocks g).labels + CompactTree.forestLabels (ts.retimeClocks g) =
        t.labels + CompactTree.forestLabels ts
      rw [rt_labels g t, rtf_labels g ts]
  termination_by structural cs
end

mutual
  private theorem rt_fixed (g : ClockLevel → ClockLevel) (T : CompactTree Y)
      (h : ∀ q ∈ T.forkNodes, g q = q) : T.retimeClocks g = T := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      have hq : g q = q := h q (by simp [CompactTree.forkNodes])
      have hcs : cs.retimeClocks g = cs :=
        rtf_fixed g cs (fun r hr => h r (by simp [CompactTree.forkNodes, hr]))
      show CompactTree.fork (g q) (cs.retimeClocks g) = CompactTree.fork q cs
      rw [hq, hcs]
  termination_by structural T

  private theorem rtf_fixed (g : ClockLevel → ClockLevel) (cs : CompactForest Y)
      (h : ∀ q ∈ CompactTree.forestForkNodes cs, g q = q) : cs.retimeClocks g = cs := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      have ht : t.retimeClocks g = t :=
        rt_fixed g t (fun r hr => h r (by simp [CompactTree.forestForkNodes, hr]))
      have hts : ts.retimeClocks g = ts :=
        rtf_fixed g ts (fun r hr => h r (by simp [CompactTree.forestForkNodes, hr]))
      show CompactForest.cons (t.retimeClocks g) (ts.retimeClocks g) = CompactForest.cons t ts
      rw [ht, hts]
  termination_by structural cs
end

mutual
  private theorem rt_windows (g : ClockLevel → ClockLevel) (T : CompactTree Y) :
      CompactTree.windowForks Set.univ (T.retimeClocks g) =
        Multiset.map g (CompactTree.windowForks Set.univ T) := by
    cases T with
    | leaf A => simp [CompactTree.retimeClocks, CompactTree.windowForks]
    | fork q cs =>
      simp only [CompactTree.retimeClocks, CompactTree.windowForks, Set.mem_univ, ite_true,
        Multiset.map_cons]
      rw [rtf_windows g cs]
  termination_by structural T

  private theorem rtf_windows (g : ClockLevel → ClockLevel) (cs : CompactForest Y) :
      CompactForest.windowForks Set.univ (cs.retimeClocks g) =
        Multiset.map g (CompactForest.windowForks Set.univ cs) := by
    cases cs with
    | nil => simp [CompactForest.retimeClocks, CompactForest.windowForks]
    | cons t ts =>
      simp only [CompactForest.retimeClocks, CompactForest.windowForks, Multiset.map_add]
      rw [rt_windows g t, rtf_windows g ts]
  termination_by structural cs
end

mutual
  private theorem rt_share (g : ClockLevel → ClockLevel) (x y : Y) (T : CompactTree Y) :
      CompactTree.shareLeaf x y (T.retimeClocks g) ↔ CompactTree.shareLeaf x y T := by
    cases T with
    | leaf A => exact Iff.rfl
    | fork q cs => exact rtf_share g x y cs
  termination_by structural T

  private theorem rtf_share (g : ClockLevel → ClockLevel) (x y : Y) (cs : CompactForest Y) :
      CompactTree.shareLeafForest x y (cs.retimeClocks g) ↔ CompactTree.shareLeafForest x y cs := by
    cases cs with
    | nil => exact Iff.rfl
    | cons t ts =>
      show (CompactTree.shareLeaf x y (t.retimeClocks g) ∨
          CompactTree.shareLeafForest x y (ts.retimeClocks g)) ↔
        (CompactTree.shareLeaf x y t ∨ CompactTree.shareLeafForest x y ts)
      rw [rt_share g x y t, rtf_share g x y ts]
  termination_by structural cs
end

mutual
  private theorem rt_shared (g : ClockLevel → ClockLevel) (hg : g 1 = 1) (x y : Y)
      (T : CompactTree Y) (h : ¬ CompactTree.shareLeaf x y T) :
      CompactTree.sharedLevel x y (T.retimeClocks g) = g (CompactTree.sharedLevel x y T) := by
    cases T with
    | leaf A =>
      show CompactTree.sharedLevel x y (CompactTree.leaf A) =
        g (CompactTree.sharedLevel x y (CompactTree.leaf A))
      simp only [CompactTree.sharedLevel, hg]
    | fork q cs =>
      show CompactTree.sharedLevelForest x y (g q) (cs.retimeClocks g) =
        g (CompactTree.sharedLevelForest x y q cs)
      exact rtf_shared g hg x y q cs h
  termination_by structural T

  private theorem rtf_shared (g : ClockLevel → ClockLevel) (hg : g 1 = 1) (x y : Y)
      (fb : ClockLevel) (cs : CompactForest Y) (h : ¬ CompactTree.shareLeafForest x y cs) :
      CompactTree.sharedLevelForest x y (g fb) (cs.retimeClocks g) =
        g (CompactTree.sharedLevelForest x y fb cs) := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      have ht : ¬ CompactTree.shareLeaf x y t := fun e => h (Or.inl e)
      have hts : ¬ CompactTree.shareLeafForest x y ts := fun e => h (Or.inr e)
      simp only [CompactForest.retimeClocks, CompactTree.sharedLevelForest, rt_labels]
      split_ifs with hc
      · exact rt_shared g hg x y t ht
      · exact rtf_shared g hg x y fb ts hts
  termination_by structural cs
end

end Retime

section Forward

variable {Y : Type}

mutual
  private theorem fw_tree (q : ClockLevel) (T : CompactTree Y) (hT : T.orderedForks)
      (hq : ∀ p cs, T = CompactTree.fork p cs → q ≤ p) : CompactTree.forward q T := by
    cases T with
    | leaf A => exact True.intro
    | fork p cs =>
      show q ≤ p ∧ CompactShape.forestClockOrdered p (CompactShape.forestShapeOf cs).1
        (CompactShape.forestShapeOf cs).2
      exact ⟨hq p cs rfl, fw_forest p cs hT⟩
  termination_by structural T

  private theorem fw_forest (p : ClockLevel) (cs : CompactForest Y)
      (hc : CompactTree.orderedForest p cs) :
      CompactShape.forestClockOrdered p (CompactShape.forestShapeOf cs).1
        (CompactShape.forestShapeOf cs).2 := by
    cases cs with
    | nil => exact True.intro
    | cons t ts =>
      obtain ⟨h1, h2, h3⟩ := hc
      show CompactTree.forward p t ∧ CompactShape.forestClockOrdered p
        (CompactShape.forestShapeOf ts).1 (CompactShape.forestShapeOf ts).2
      exact ⟨fw_tree p t h2 (fun q' cs' e => le_of_lt (h1 q' cs' e)), fw_forest p ts h3⟩
  termination_by structural cs
end

private theorem fw_root (T : CompactTree Y) (hT : T.orderedForks) : CompactTree.forward 0 T :=
  fw_tree 0 T hT (fun _ _ _ => zero_le)

end Forward

section Size

variable {Y : Type}

mutual
  private theorem rt_size (g : ClockLevel → ClockLevel) (T : CompactTree Y) :
      (T.retimeClocks g).size = T.size := by
    cases T with
    | leaf A => rfl
    | fork q cs => simp only [CompactTree.retimeClocks, CompactTree.size, rtf_size g cs]
  termination_by structural T

  private theorem rtf_size (g : ClockLevel → ClockLevel) (cs : CompactForest Y) :
      (cs.retimeClocks g).size = cs.size := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.retimeClocks, CompactForest.size, rt_size g t, rtf_size g ts]
  termination_by structural cs
end

end Size

section Slots

private theorem ov_le_one (x : ClockLevel) : x ≤ 1 :=
  Subtype.coe_le_coe.mp (by simpa using x.2.2)

private theorem ov_mem_Ioo (x : ClockLevel) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    x ∈ Ioo (0 : ClockLevel) 1 :=
  ⟨lt_of_le_of_ne zero_le (Ne.symm h0), lt_of_le_of_ne (ov_le_one x) h1⟩

private theorem slots_pred (ν : Measure ClockLevel) (A : ClockLevel → Prop)
    (hA : ∀ᵐ x ∂ν, A x) (us : List ClockLevel) (σ : Times) (u : ClockLevel) (hu : u ∈ us) :
    SlotsAE ν (fun τ => A (τ u)) us σ := by
  induction us generalizing σ with
  | nil => cases hu
  | cons v us ih =>
    by_cases he : u ∈ us
    · exact Filter.Eventually.of_forall fun r => ih (Function.update σ v r) he
    · have hv : u = v := (List.mem_cons.mp hu).resolve_right he
      subst v
      refine hA.mono fun r hr => SlotsAE.if_invariant us (Function.update σ u r) _ ?_ ?_
      · simpa only [Function.update_self] using hr
      · intro w hw τ t ht
        have hn : u ≠ w := fun hh => he (hh ▸ hw)
        simpa only [Function.update_of_ne hn] using ht

end Slots

section Core

private abbrev NY := MarkedNames.Name (SKSharp.JointName 1)

private theorem core (ν : Measure ClockLevel) (hν : ∀ x : ClockLevel, ν {x} = 0)
    (z : LongList) (I : Cavity.Labels) (a₀ b₀ : SKSharp.JointName 1)
    (bs : Observations NY) (l : List (NY × ClockLevel))
    (hz : z.2 < z.1) (h0 : 0 < z.2) (hbs : bs.map Prod.fst = [z.2]) (hbl : bs.length = 1)
    (H : Sites.CombPanel a₀ b₀ z.1 0 bs l I) (hl : l.length = 6) :
    ∀ r ∈ routes 0 l (Sites.historyTree a₀ b₀ z.1 bs),
      r.freeSlots.Nodup ∧ r.freeSlots.length ≤ 6 ∧
        SlotsAE ν (SKSharp.Long.Taylor.Valid z I r) r.freeSlots id := by
  intro r hr
  have hforks : ∀ q, q ∈ (Sites.historyTree a₀ b₀ z.1 bs).forkNodes ↔ q = z.2 ∨ q = z.1 := by
    intro q
    rw [comb_forks (x := Sum.inl a₀) (y := Sum.inl b₀) (b := bs) (p := z.1) q, hbs]
    simp
  have hW : (CompactTree.windowForks Set.univ (Sites.historyTree a₀ b₀ z.1 bs)).Nodup := by
    rw [comb_clocks, Multiset.add_comm, Multiset.cons_add, zero_add, Multiset.cons_coe]
    exact Multiset.coe_nodup.mpr H.unique
  have hfresh : Unused 0 (Sites.historyTree a₀ b₀ z.1 bs) l := H.fresh
  have hsz : (Sites.historyTree a₀ b₀ z.1 bs).size = 6 := by
    rw [comb_size, hbl]
  have hlen : r.freeSlots.length ≤ 6 := by
    have h1 := (freeSlots_sub hr).length_le
    rw [List.length_map, hl] at h1
    exact h1
  refine ⟨freeSlots_unique hfresh hr, hlen, ?_⟩
  have hnot : ∀ u ∈ r.freeSlots, u ≠ 0 ∧ u ≠ z.1 ∧ u ≠ z.2 ∧ u ≠ 1 := by
    intro u hu
    have hd := freeSlots_disjoint hfresh hr hu
    simp only [Finset.mem_insert, not_or] at hd
    obtain ⟨hd0, hdk⟩ := hd
    exact ⟨hd0, fun e => hdk ((hforks u).2 (Or.inr e)), fun e => hdk ((hforks u).2 (Or.inl e)),
      fun e => (Sites.CombPanel.route_top H hr) (e ▸ hu)⟩
  have hcls : ∀ x ∈ r.tree.forkNodes, x ∈ r.freeSlots ∨ x = z.1 ∨ x = z.2 := by
    intro x hx
    rcases (route_has_slot hr x).mp hx with h | h
    · exact Or.inl h
    · rcases (hforks x).1 h with h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl h')
  have hlab : r.tree.labels = (MarkedNames.active (O := SKSharp.JointName 1) I).val :=
    Sites.CombPanel.route_labels H hr
  have valid_of : ∀ τ : Times, (∀ u ∈ r.freeSlots, τ u ∈ Ioo (0 : ClockLevel) 1) →
      (∀ u ∈ r.freeSlots, τ u ≠ z.1) → (∀ u ∈ r.freeSlots, τ u ≠ z.2) →
      (∀ u ∈ r.freeSlots, ∀ v ∈ r.freeSlots, u ≠ v → τ u ≠ τ v) →
      (τ 0 = 0 ∧ τ z.1 = z.1 ∧ τ z.2 = z.2 ∧ τ 1 = 1) →
      SKSharp.Long.Taylor.Valid z I r τ := by
    intro τ hI hz1 hz2 hsep hfix
    have hfixT : ∀ q ∈ (Sites.historyTree a₀ b₀ z.1 bs).forkNodes, τ q = q := by
      intro q hq
      rcases (hforks q).1 hq with h | h
      · rw [h]; exact hfix.2.2.1
      · rw [h]; exact hfix.2.1
    have hretT : (Sites.historyTree a₀ b₀ z.1 bs).retimeClocks τ =
        Sites.historyTree a₀ b₀ z.1 bs :=
      rt_fixed τ _ hfixT
    refine ⟨hfix, fun u hu => ⟨hz1 u hu, hz2 u hu, hI u hu⟩, hsep, ?_, ?_, ?_, ?_, ?_⟩
    · show (CompactTree.windowForks Set.univ (r.tree.retimeClocks τ)).Nodup
      rw [rt_windows]
      refine Multiset.Nodup.map_on ?_ (route_unique_clocks hfresh hr hW)
      intro x hx y hy hxy
      have hxk := ((CompactTree.mem_windowForks Set.univ x r.tree).mp hx).2
      have hyk := ((CompactTree.mem_windowForks Set.univ y r.tree).mp hy).2
      rcases hcls x hxk with hxS | hx1 | hx2 <;> rcases hcls y hyk with hyS | hy1 | hy2
      · by_contra hne
        exact hsep x hxS y hyS hne hxy
      · subst hy1
        rw [hfix.2.1] at hxy
        exact absurd hxy (hz1 x hxS)
      · subst hy2
        rw [hfix.2.2.1] at hxy
        exact absurd hxy (hz2 x hxS)
      · subst hx1
        rw [hfix.2.1] at hxy
        exact absurd hxy.symm (hz1 y hyS)
      · subst hx1
        subst hy1
        rfl
      · subst hx1
        subst hy2
        rw [hfix.2.1, hfix.2.2.1] at hxy
        exact absurd hxy hz.ne'
      · subst hx2
        rw [hfix.2.2.1] at hxy
        exact absurd hxy.symm (hz2 y hyS)
      · subst hx2
        subst hy1
        rw [hfix.2.2.1, hfix.2.1] at hxy
        exact absurd hxy hz.ne
      · subst hx2
        subst hy2
        rfl
    · intro hall
      have hT0 : StrictAt (τ 0) ((Sites.historyTree a₀ b₀ z.1 bs).retimeClocks τ) := by
        rw [hretT, hfix.1, comb_order, hbs]
        simp [h0, hz, lt_trans h0 hz]
      obtain ⟨_, hord⟩ := (order_route τ hr).mpr ⟨hT0, hall⟩
      exact ⟨hord, fw_root _ hord⟩
    · show CompactTree.size (r.tree.retimeClocks τ) ≤ 18
      rw [rt_size]
      have h1 := (route_size hr).1
      omega
    · show (r.tree.retimeClocks τ).labels = (MarkedNames.active (O := SKSharp.JointName 1) I).val
      rw [rt_labels]
      exact hlab
    · intro i hi hns
      have hact : ∀ b : Bool,
          MarkedNames.mark (O := SKSharp.JointName 1) i b ∈
            MarkedNames.active (O := SKSharp.JointName 1) I := by
        intro b
        cases b <;> simp [MarkedNames.active, MarkedNames.mark, hi]
      have hmem : ∀ b : Bool, MarkedNames.mark (O := SKSharp.JointName 1) i b ∈ r.tree.labels :=
        fun b => by
          rw [hlab]
          exact Finset.mem_val.mpr (hact b)
      have hnd : r.tree.labels.Nodup := by
        rw [hlab]
        exact (MarkedNames.active (O := SKSharp.JointName 1) I).nodup
      have hns' : ¬ CompactTree.shareLeaf (MarkedNames.mark (O := SKSharp.JointName 1) i false)
          (MarkedNames.mark (O := SKSharp.JointName 1) i true) r.tree :=
        fun h => hns ((rt_share τ _ _ r.tree).mpr h)
      have hsl := CompactTree.sharedLevel_mem hnd (hmem false) (hmem true) hns'
      have hlev : CompactTree.sharedLevel (MarkedNames.mark (O := SKSharp.JointName 1) i false)
          (MarkedNames.mark (O := SKSharp.JointName 1) i true) (r.tree.retimeClocks τ) =
          τ (CompactTree.sharedLevel (MarkedNames.mark (O := SKSharp.JointName 1) i false)
            (MarkedNames.mark (O := SKSharp.JointName 1) i true) r.tree) :=
        rt_shared τ hfix.2.2.2 _ _ r.tree hns'
      show CompactTree.sharedLevel (MarkedNames.mark (O := SKSharp.JointName 1) i false)
            (MarkedNames.mark (O := SKSharp.JointName 1) i true) (r.tree.retimeClocks τ) = z.1 ∨
          CompactTree.sharedLevel (MarkedNames.mark (O := SKSharp.JointName 1) i false)
            (MarkedNames.mark (O := SKSharp.JointName 1) i true) (r.tree.retimeClocks τ) = z.2 ∨
          ∃ u ∈ r.freeSlots, CompactTree.sharedLevel
            (MarkedNames.mark (O := SKSharp.JointName 1) i false)
            (MarkedNames.mark (O := SKSharp.JointName 1) i true) (r.tree.retimeClocks τ) = τ u
      rw [hlev]
      rcases (route_has_slot hr _).mp hsl with hq | hq
      · exact Or.inr (Or.inr ⟨_, hq, rfl⟩)
      · rcases (hforks _).1 hq with h1 | h1
        · exact Or.inr (Or.inl (by rw [h1, hfix.2.2.1]))
        · exact Or.inl (by rw [h1, hfix.2.1])

  have hIoo : ∀ᵐ x ∂ν, x ∈ Ioo (0 : ClockLevel) 1 :=
    ((ae_time_ne hν 0).and (ae_time_ne hν 1)).mono fun x hx => ov_mem_Ioo x hx.1 hx.2
  have C1 : SlotsAE ν (fun τ => ∀ u ∈ r.freeSlots, τ u ∈ Ioo (0 : ClockLevel) 1) r.freeSlots id :=
    SlotsAE.forall_list r.freeSlots r.freeSlots id (fun τ u => τ u ∈ Ioo (0 : ClockLevel) 1)
      (fun u hu => slots_pred ν (fun x => x ∈ Ioo (0 : ClockLevel) 1) hIoo r.freeSlots id u hu)
  have C2 : SlotsAE ν (fun τ => ∀ u ∈ r.freeSlots, τ u ≠ z.1) r.freeSlots id :=
    SlotsAE.forall_list r.freeSlots r.freeSlots id (fun τ u => τ u ≠ z.1)
      (fun u hu => slots_pred ν (fun x => x ≠ z.1) (ae_time_ne hν z.1) r.freeSlots id u hu)
  have C3 : SlotsAE ν (fun τ => ∀ u ∈ r.freeSlots, τ u ≠ z.2) r.freeSlots id :=
    SlotsAE.forall_list r.freeSlots r.freeSlots id (fun τ u => τ u ≠ z.2)
      (fun u hu => slots_pred ν (fun x => x ≠ z.2) (ae_time_ne hν z.2) r.freeSlots id u hu)
  have C4 : SlotsAE ν
      (fun τ => ∀ u ∈ r.freeSlots, ∀ v ∈ r.freeSlots, u ≠ v → τ u ≠ τ v) r.freeSlots id :=
    SlotsAE.forall_list r.freeSlots r.freeSlots id
      (fun τ u => ∀ v ∈ r.freeSlots, u ≠ v → τ u ≠ τ v)
      (fun u hu => SlotsAE.forall_list r.freeSlots r.freeSlots id
        (fun τ v => u ≠ v → τ u ≠ τ v)
        (fun v _ => by
          by_cases huv : u = v
          · exact SlotsAE.mono r.freeSlots id
              (SlotsAE.if_invariant r.freeSlots id (fun _ => True) trivial
                (fun _ _ _ _ _ => trivial))
              (fun τ _ hne => absurd huv hne)
          · exact SlotsAE.mono r.freeSlots id
              (SlotsAE.avoid_pair hν r.freeSlots id u v huv (Or.inl hu))
              (fun τ h _ => h)))
  have C5 : SlotsAE ν (fun τ => τ 0 = 0 ∧ τ z.1 = z.1 ∧ τ z.2 = z.2 ∧ τ 1 = 1)
      r.freeSlots id :=
    SlotsAE.if_invariant r.freeSlots id (fun τ => τ 0 = 0 ∧ τ z.1 = z.1 ∧ τ z.2 = z.2 ∧ τ 1 = 1)
      ⟨rfl, rfl, rfl, rfl⟩
      (fun u hu τ t ht => by
        obtain ⟨e0, e1, e2, e3⟩ := ht
        obtain ⟨n0, n1, n2, n3⟩ := hnot u hu
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (Ne.symm n0)]; exact e0
        · rw [Function.update_of_ne (Ne.symm n1)]; exact e1
        · rw [Function.update_of_ne (Ne.symm n2)]; exact e2
        · rw [Function.update_of_ne (Ne.symm n3)]; exact e3)
  have hall := SlotsAE.and r.freeSlots id
    (SlotsAE.and r.freeSlots id
      (SlotsAE.and r.freeSlots id (SlotsAE.and r.freeSlots id C1 C2) C3) C4) C5
  refine SlotsAE.mono r.freeSlots id hall (fun τ h => ?_)
  obtain ⟨⟨⟨⟨hI, hz1⟩, hz2⟩, hsep⟩, hfix⟩ := h
  exact valid_of τ hI hz1 hz2 hsep hfix

end Core

public theorem TaylorAssignments : SKSharp.Long.Taylor.AssignmentsStatement := by
  intro d hd z hz I _ l hl r hr
  obtain ⟨hzlt, _, hAt2, _, _⟩ := hz
  have h0 : 0 < z.2 := hAt2.1.1
  obtain ⟨H, hl6⟩ := hl
  have hbs : (SKSharp.jointPast (fun _ : Fin 1 => z.2)).map Prod.fst = [z.2] := by
    simp [SKSharp.jointPast]
  have hbl : (SKSharp.jointPast (fun _ : Fin 1 => z.2)).length = 1 := by
    simp [SKSharp.jointPast]
  exact core (SKSharp.Long.Taylor.Law d) (SKSharp.Long.Taylor.Base.noAtoms hd) z I
    SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b (SKSharp.jointPast (fun _ : Fin 1 => z.2)) l
    hzlt h0 hbs hbl H hl6 r hr

end SKSharp.Long.Proofs
