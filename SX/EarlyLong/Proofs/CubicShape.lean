module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

open scoped Classical
open SKSharp.Heat SKSharp.Heat.Placement

private abbrev NM := SKSharp.Heat.MarkedNames.Name (SKSharp.JointName 0)

private theorem jt_eq (p : ClockLevel) :
    SKSharp.jointTree (SKSharp.EL.emptyTimes p) =
      CompactTree.fork p (CompactForest.cons
        (CompactTree.twig (Sum.inl SKSharp.EL.cubeLeft : NM))
        (CompactForest.cons (CompactTree.twig (Sum.inl SKSharp.EL.cubeRight : NM))
          CompactForest.nil)) := rfl

mutual
  private theorem retime_tree_wf {X : Type} (g : ClockLevel → ClockLevel) (T : CompactTree X) :
      (T.retimeClocks g).windowForks Set.univ = (T.windowForks Set.univ).map g := by
    cases T with
    | leaf A => simp [CompactTree.retimeClocks, CompactTree.windowForks]
    | fork q cs =>
      simp [CompactTree.retimeClocks, CompactTree.windowForks, retime_forest_wf g cs]
  termination_by structural T

  private theorem retime_forest_wf {X : Type} (g : ClockLevel → ClockLevel) (cs : CompactForest X) :
      (cs.retimeClocks g).windowForks Set.univ = (cs.windowForks Set.univ).map g := by
    cases cs with
    | nil => simp [CompactForest.retimeClocks, CompactForest.windowForks]
    | cons T ts =>
      simp [CompactForest.retimeClocks, CompactForest.windowForks, retime_tree_wf g T,
        retime_forest_wf g ts]
  termination_by structural cs
end

private theorem jt_wf (p : ClockLevel) :
    (SKSharp.jointTree (SKSharp.EL.emptyTimes p)).windowForks Set.univ = p ::ₘ 0 := by
  rw [jt_eq]
  simp [CompactTree.windowForks, CompactForest.windowForks, CompactTree.twig]

private theorem jt_size (p : ClockLevel) :
    (SKSharp.jointTree (SKSharp.EL.emptyTimes p)).size = 3 := by
  rw [jt_eq]
  simp [CompactTree.size, CompactForest.size, CompactTree.twig]

public theorem CubicShape : SKSharp.EL.CubicShapeStatement := by
  intro s r _hp σ hgood hallowed
  have hg : σ 0 = 0 ∧ σ r.p = r.p ∧ Set.InjOn σ (↑r.slots : Set ClockLevel) := hgood
  obtain ⟨_, hσp, hinj⟩ := hg

  have hO : ((SKSharp.jointTree (SKSharp.EL.emptyTimes r.p)).retimeClocks σ).orderedForks := by
    rw [jt_eq]
    simp [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.orderedForks,
      CompactTree.orderedForest, CompactTree.twig]
  have hL : ((SKSharp.jointTree (SKSharp.EL.emptyTimes r.p)).retimeClocks σ).occupied := by
    rw [jt_eq]
    simp [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.occupied,
      CompactForest.occupied, CompactForest.length, CompactTree.twig]
  obtain ⟨hOrd, _hOcc, hLab, hTrim⟩ := route_realize σ r.placed hallowed hO hL

  have hlen : r.tape.length = 6 := by
    have h := congrArg List.length r.names
    rw [List.length_map, SKSharp.Heat.CompactRow.tags_card, r.card] at h
    omega

  have hT0l : ((SKSharp.jointTree (SKSharp.EL.emptyTimes r.p)).retimeClocks σ).labels =
      (Sum.inl SKSharp.EL.cubeLeft : NM) ::ₘ (Sum.inl SKSharp.EL.cubeRight : NM) ::ₘ 0 := by
    rw [jt_eq]
    simp [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.labels,
      CompactTree.forestLabels, CompactTree.twig]
  have hact0 : (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName 0) (∅ : Finset ℕ)).val =
      (Sum.inl SKSharp.EL.cubeLeft : NM) ::ₘ (Sum.inl SKSharp.EL.cubeRight : NM) ::ₘ 0 := by
    have hnd : ((Sum.inl SKSharp.EL.cubeLeft : NM) ::ₘ (Sum.inl SKSharp.EL.cubeRight : NM) ::ₘ 0).Nodup := by
      simp [SKSharp.EL.cubeLeft, SKSharp.EL.cubeRight]
    refine (Multiset.Nodup.ext (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName 0)
      (∅ : Finset ℕ)).nodup hnd).2 ?_
    intro a
    rcases a with o | ⟨i, b⟩
    · obtain ⟨x, b⟩ := o
      cases x with
      | none => cases b <;> simp [SKSharp.EL.cubeLeft, SKSharp.EL.cubeRight]
      | some j => exact j.elim0
    · show SKSharp.Heat.MarkedNames.mark (O := SKSharp.JointName 0) i b ∈ _ ↔ _
      simp [SKSharp.Heat.MarkedNames.active_mark]
  have hnames : (r.tree σ).labels = (SKSharp.Heat.MarkedNames.active r.A).val := by
    show (r.R.tree.retimeClocks σ).labels = _
    rw [hLab, r.names, hT0l, ← hact0]
    exact SKSharp.Heat.MarkedNames.tags_labels (O := SKSharp.JointName 0) r.A

  let keep : NM → Prop := fun x => x = Sum.inl SKSharp.EL.cubeLeft ∨ x = Sum.inl SKSharp.EL.cubeRight
  have hkeep : ∀ z ∈ r.tape, ¬ keep z.1 := by
    intro z hz hk
    have hm : z.1 ∈ r.tape.map Prod.fst := List.mem_map_of_mem hz
    rw [r.names] at hm
    rcases hk with hk | hk <;> rw [hk] at hm <;>
      simp [SKSharp.Cavity.tags, SKSharp.Heat.MarkedNames.marks,
        SKSharp.Heat.MarkedNames.mark] at hm
  have hT0tr : ((SKSharp.jointTree (SKSharp.EL.emptyTimes r.p)).retimeClocks σ).trimKeep keep =
      some ((SKSharp.jointTree (SKSharp.EL.emptyTimes r.p)).retimeClocks σ) := by
    rw [jt_eq]
    simp [keep, CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.trimKeep,
      CompactForest.trimKeep, CompactTree.twig]
  have hU : (r.tree σ).trimKeep keep =
      some ((SKSharp.jointTree (SKSharp.EL.emptyTimes r.p)).retimeClocks σ) := by
    show (r.R.tree.retimeClocks σ).trimKeep keep = _
    rw [hTrim keep hkeep, hT0tr]

  have hgeo := s.Q.trimmed_pair_geometry s.D.profile.val s.D.profile.property
    (fun q => SKSharp.actualFree_atomless s.clock s.transport q) keep (r.tree σ)
    ((SKSharp.jointTree (SKSharp.EL.emptyTimes r.p)).retimeClocks σ) hOrd
    (x := Sum.inl SKSharp.EL.cubeLeft) (y := Sum.inl SKSharp.EL.cubeRight)
    (Or.inl rfl) (Or.inr rfl)
    (by
      rw [hnames]
      convert Multiset.count_eq_one_of_mem (SKSharp.Heat.MarkedNames.active r.A).nodup
        (SKSharp.Heat.MarkedNames.active_original r.A SKSharp.EL.cubeLeft))
    (by
      rw [hnames]
      convert Multiset.count_eq_one_of_mem (SKSharp.Heat.MarkedNames.active r.A).nodup
        (SKSharp.Heat.MarkedNames.active_original r.A SKSharp.EL.cubeRight))
    hU
  have hT0sl : ((SKSharp.jointTree (SKSharp.EL.emptyTimes r.p)).retimeClocks σ).sharedLevel
      (Sum.inl SKSharp.EL.cubeLeft : NM) (Sum.inl SKSharp.EL.cubeRight : NM) = r.p := by
    rw [jt_eq]
    simp [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.sharedLevel,
      CompactTree.sharedLevelForest, CompactTree.labels, CompactTree.twig, hσp,
      SKSharp.EL.cubeLeft, SKSharp.EL.cubeRight]
  have hold : (r.tree σ).sharedLevel (Sum.inl SKSharp.EL.cubeLeft : NM)
      (Sum.inl SKSharp.EL.cubeRight : NM) = r.p :=
    hgeo.2.trans hT0sl

  have hmemw : ∀ x ∈ r.R.tree.windowForks Set.univ, x ∈ r.slots := by
    intro x hx
    rw [route_clocks r.placed, jt_wf r.p] at hx
    simp only [Multiset.mem_add, Multiset.mem_coe, Multiset.mem_cons, Multiset.notMem_zero,
      or_false] at hx
    show x ∈ SKSharp.EL.cubeSlots r.p r.R.freeSlots
    unfold SKSharp.EL.cubeSlots
    rw [Finset.mem_insert, List.mem_toFinset]
    rcases hx with hx | hx
    · exact Or.inr hx
    · exact Or.inl hx
  have hnd : (r.R.tree.windowForks Set.univ).Nodup :=
    route_unique_clocks r.unused r.placed (by rw [jt_wf r.p]; simp)
  have honce : ((r.tree σ).windowForks Set.univ).Nodup := by
    show ((r.R.tree.retimeClocks σ).windowForks Set.univ).Nodup
    rw [retime_tree_wf σ r.R.tree]
    exact Multiset.Nodup.map_on (fun x hx y hy hxy => hinj (hmemw x hx) (hmemw y hy) hxy) hnd
  have hslots : ∀ z ∈ (r.tree σ).forkNodes, ∃ u ∈ r.slots, σ u = z := by
    intro z hz
    have h1 : z ∈ (r.tree σ).windowForks Set.univ :=
      (CompactTree.mem_windowForks Set.univ z _).mpr ⟨Set.mem_univ _, hz⟩
    change z ∈ (r.R.tree.retimeClocks σ).windowForks Set.univ at h1
    rw [retime_tree_wf σ r.R.tree, Multiset.mem_map] at h1
    obtain ⟨u, hu, hσu⟩ := h1
    exact ⟨u, hmemw u hu, hσu⟩

  have hsize : (r.tree σ).size ≤ 18 := by
    show (r.R.tree.retimeClocks σ).size ≤ 18
    rw [CompactTree.retimeClocks_size]
    have h := (route_size r.placed).1
    rw [jt_size, hlen] at h
    omega
  exact ⟨hOrd, hnames, hsize, honce, hslots, hold⟩

end SKSharp.EarlyLong.Proofs
