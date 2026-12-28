module
public import SX.Short.Statements.MeanHigh

namespace SKSharp.Short.Proofs

open SKSharp.Heat SKSharp.Heat.Placement
open scoped Classical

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

private theorem scalar_realize {X : Type} (x y : X) (q : ClockLevel)
    (σ : ClockLevel → ClockLevel) :
    ((combTree x y q []).retimeClocks σ).orderedForks ∧
      ((combTree x y q []).retimeClocks σ).occupied := by
  rw [comb_empty]
  simp [SKSharp.Scalar.scalarPairTree, CompactTree.retimeClocks, CompactForest.retimeClocks,
    CompactTree.orderedForks, CompactTree.orderedForest, CompactTree.occupied,
    CompactForest.occupied, CompactTree.twig, CompactForest.length]

private theorem factor_zero {X : Type} (w : CompactWeights) {R : Route X}
    (σ : ClockLevel → ClockLevel) {d : Draw} (hd : d ∈ R.draws) (hn : ¬ d.Allows σ) :
    R.factor w σ = 0 := by
  unfold Route.factor
  exact List.prod_eq_zero (List.mem_map.mpr ⟨d, hd, by simp [Draw.gate, hn]⟩)

private theorem free_facts {X : Type} {a : ClockLevel} {T : CompactTree X}
    {l : List (X × ClockLevel)} {R : Route X} (h : Unused a T l) (hR : R ∈ routes a l T)
    {q : ClockLevel} (hq : q ∈ R.freeSlots) : q ≠ a ∧ q ∉ T.forkNodes := by
  obtain ⟨z, hz, he⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hq)
  subst he
  exact h.2 z hz

private theorem legal_part {a : ℕ} (c : SKSharp.ShortPanel 0 a) (R : SKSharp.ShortRoute 0)
    (p : ClockLevel) (σ τ : ClockLevel → ClockLevel)
    (hR : R ∈ routes 0 c.tags
      (SKSharp.Heat.Sites.historyTree ((none, false) : SKSharp.JointName 0)
        ((none, true) : SKSharp.JointName 0) c.p (SKSharp.jointPast c.v)))
    (hlive : ∀ i ∈ Finset.range a,
      ¬ R.tree.shareLeaf (MarkedNames.mark i false) (MarkedNames.mark i true))
    (hτ : τ = Function.update (Function.update (Function.update σ c.p p) 0 0) 1 1)
    (hl : ∀ d ∈ R.draws, d.Allows τ) :
    (R.tree.retimeClocks τ).orderedForks ∧
      (R.tree.retimeClocks τ).labels =
        (MarkedNames.active (O := SKSharp.JointName 0) (Finset.range a)).val ∧
      ∀ j ∈ Finset.range a,
        ¬ (R.tree.retimeClocks τ).shareLeaf (MarkedNames.mark j false) (MarkedNames.mark j true) ∧
        (R.tree.retimeClocks τ).sharedLevel (MarkedNames.mark j false) (MarkedNames.mark j true) =
          if R.tree.sharedLevel (MarkedNames.mark j false) (MarkedNames.mark j true) ∈ R.freeSlots
          then σ (R.tree.sharedLevel (MarkedNames.mark j false) (MarkedNames.mark j true))
          else p := by
  have hTop : (1 : ClockLevel) ∉ R.freeSlots := SKSharp.Heat.Sites.CombPanel.route_top c.valid hR
  have hLab := SKSharp.Heat.Sites.CombPanel.route_labels c.valid hR
  have hpiv : c.p ∈ (SKSharp.Heat.Sites.historyTree ((none, false) : SKSharp.JointName 0)
      ((none, true) : SKSharp.JointName 0) c.p (SKSharp.jointPast c.v)).forkNodes :=
    SKSharp.Heat.Sites.history_pivot
  have hbnil : SKSharp.jointPast c.v = [] := by simp [SKSharp.jointPast]
  have hcpI := c.interior c.p (by simp)
  have hcp0 : c.p ≠ 0 := hcpI.1.ne'
  have hcp1 : c.p ≠ 1 := hcpI.2.ne
  have hτ1 : τ 1 = 1 := by rw [hτ, Function.update_self]
  have hτcp : τ c.p = p := by
    rw [hτ, Function.update_of_ne hcp1, Function.update_of_ne hcp0, Function.update_self]
  have hfree : ∀ q ∈ R.freeSlots, τ q = σ q := by
    intro q hq
    obtain ⟨h0, hp⟩ := free_facts c.valid.fresh hR hq
    have hq1 : q ≠ 1 := by
      intro e
      rw [e] at hq
      exact hTop hq
    have hqp : q ≠ c.p := by
      intro e
      apply hp
      rw [e]
      exact hpiv
    rw [hτ, Function.update_of_ne hq1, Function.update_of_ne h0, Function.update_of_ne hqp]
  have hsc : ((SKSharp.Heat.Sites.historyTree ((none, false) : SKSharp.JointName 0)
        ((none, true) : SKSharp.JointName 0) c.p (SKSharp.jointPast c.v)).retimeClocks τ).orderedForks ∧
      ((SKSharp.Heat.Sites.historyTree ((none, false) : SKSharp.JointName 0)
        ((none, true) : SKSharp.JointName 0) c.p (SKSharp.jointPast c.v)).retimeClocks τ).occupied := by
    rw [hbnil]
    exact scalar_realize _ _ c.p τ
  obtain ⟨hOrd, -, -, -⟩ := route_realize τ hR hl hsc.1 hsc.2
  refine ⟨hOrd, ?_, ?_⟩
  · rw [rt_labels, hLab]
  · intro j hj
    have hns : ¬ R.tree.shareLeaf (MarkedNames.mark j false) (MarkedNames.mark j true) :=
      hlive j hj
    refine ⟨fun h => hns ((rt_share τ _ _ R.tree).mp h), ?_⟩
    rw [rt_shared τ hτ1 _ _ R.tree hns]
    split_ifs with hf
    · exact hfree _ hf
    · have hmem : R.tree.sharedLevel (MarkedNames.mark j false) (MarkedNames.mark j true) ∈
          R.tree.forkNodes :=
        CompactTree.sharedLevel_mem
          (by rw [hLab]; exact Finset.nodup _)
          (by rw [hLab, Finset.mem_val, MarkedNames.active_mark]; exact hj)
          (by rw [hLab, Finset.mem_val, MarkedNames.active_mark]; exact hj)
          hns
      rcases (route_has_slot hR _).mp hmem with h1 | h1
      · exact absurd h1 hf
      · have h2 := (comb_forks _).mp h1
        rcases h2 with h2 | h2
        · rw [hbnil] at h2
          simp at h2
        · rw [h2, hτcp]

public theorem MeanGeometry : SKSharp.Mean.GeometryStatement := by
  intro s n x f a c ha R hmix
  have ha4 : a ≤ 4 := (Finset.mem_Icc.mp ha).2
  obtain ⟨hR, hlive, -⟩ := hmix
  have hR0 : R ∈ routes 0 c.tags
      (SKSharp.Heat.Sites.historyTree ((none, false) : SKSharp.JointName 0)
        ((none, true) : SKSharp.JointName 0) c.p (SKSharp.jointPast c.v)) := hR
  have hU : R.freeSlots.Nodup := freeSlots_unique c.valid.fresh hR0
  have hzero : (0 : ClockLevel) ∉ R.freeSlots := fun h => (free_facts c.valid.fresh hR0 h).1 rfl
  have hlen : R.freeSlots.length ≤ 8 := by
    have h1 := (freeSlots_sub hR0).length_le
    have h2 := congrArg List.length c.valid.tags_eq
    rw [List.length_map] at h1
    rw [List.length_map] at h2
    rw [CompactRow.tags_card, Finset.card_range] at h2
    omega
  unfold SKSharp.Mean.geometry
  refine ⟨hU, hzero, hlen, fun p _ σ => ⟨fun hn => ?_, fun hl => ?_⟩⟩
  · have hex : ∃ d ∈ R.draws, ¬ d.Allows (c.clock (SKSharp.Mean.chart p) σ) := by
      unfold SKSharp.ShortPanel.legal at hn
      by_contra hcon
      exact hn (fun d hd => by_contra fun h => hcon ⟨d, hd, h⟩)
    obtain ⟨d, hd, hd'⟩ := hex
    unfold SKSharp.ShortPanel.coeff
    rw [factor_zero _ _ hd hd', zero_mul]
  · exact legal_part c R p σ (c.clock (SKSharp.Mean.chart p) σ) hR0 hlive rfl hl

end SKSharp.Short.Proofs
