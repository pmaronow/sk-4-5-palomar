module
public import SX.Move.Statements.Strict

namespace SKSharp.Move.Proofs

open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Scalar SKUpper
open Set

private theorem avoid_mapped {X : Type} (φ : ClockLevel → ClockLevel) (hφ : Monotone φ)
    (t : ClockLevel) (B : List (ClockLevel × X × X)) :
    (∀ q ∈ B.map Prod.fst, q ≤ t) →
    (comb (B.map fun z => (φ z.1, z.2))).avoidsWindow (Ioo (φ t) 1) := by
  induction B with
  | nil => intro _; trivial
  | cons w B ih =>
    obtain ⟨q, c, d⟩ := w
    intro h
    have hq : q ≤ t := h q (by simp)
    have hB : ∀ r ∈ B.map Prod.fst, r ≤ t := fun r hr => h r (by simp [hr])
    have hφq : φ q ≤ φ t := hφ hq
    simp only [List.map_cons, comb, Spine.avoidsWindow, CompactForest.windowForks,
      CompactTree.windowForks_twig, add_zero, true_and, and_true]
    exact ⟨fun hm => absurd hm.1 (not_lt.mpr hφq), ih hB⟩

private theorem strict_mapped {X : Type} (x y : X) (φ : ClockLevel → ClockLevel)
    (hφ : StrictMono φ) (h₀ : φ 0 = 0) (t z : ClockLevel) (B : List (ClockLevel × X × X))
    (hB : ∀ q ∈ B.map Prod.fst, q ≤ t) (hz : φ t < z)
    (hS : StrictAt 0 (combTree x y 1 B)) :
    StrictAt 0 (combTree x y z (B.map fun w => (φ w.1, w.2))) := by
  refine (comb_order _ _ _ _ _).mpr ?_
  have hC : (B.map fun w => (φ w.1, w.2)).map Prod.fst = (B.map Prod.fst).map φ := by
    simp [List.map_map, Function.comp_def]
  rw [hC]
  have hP := (comb_order _ _ _ _ _).mp hS
  have hP1 : List.Pairwise (· < ·) (0 :: B.map Prod.fst) :=
    hP.sublist (List.Sublist.cons_cons 0 (List.sublist_append_left _ _))
  have hP2 : List.Pairwise (· < ·) ((0 :: B.map Prod.fst).map φ) :=
    List.pairwise_map.mpr (hP1.imp (by intro a b h; exact hφ h))
  rw [List.map_cons, h₀] at hP2
  rw [← List.cons_append]
  refine List.pairwise_append.mpr ⟨hP2, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  subst hb
  rcases List.mem_cons.mp ha with rfl | ha'
  · have h0 : φ 0 ≤ φ t := hφ.monotone bot_le
    rw [h₀] at h0
    exact lt_of_le_of_lt h0 hz
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha'
    exact lt_of_le_of_lt (hφ.monotone (hB q hq)) hz

private theorem retime_mapped {X : Type} (x y : X) (φ g : ClockLevel → ClockLevel)
    (hgφ : ∀ q, g (φ q) = q) (B : List (ClockLevel × X × X)) :
    ∀ p : ClockLevel,
      (combTree x y p (B.map fun w => (φ w.1, w.2))).retimeClocks g = combTree x y (g p) B := by
  induction B with
  | nil =>
    intro p
    simp [comb_empty, scalarPairTree, CompactTree.retimeClocks, CompactForest.retimeClocks]
  | cons w B ih =>
    obtain ⟨q, c, d⟩ := w
    intro p
    simp only [List.map_cons, comb_cons, CompactTree.retimeClocks, CompactForest.retimeClocks,
      CompactTree.retimeTwig, hgφ, ih]

private theorem labels_mapped {X : Type} (x y : X) (B : List (ClockLevel × X × X)) (p : ClockLevel) :
    (combTree x y p B).labels = (combTree x y 1 B).labels := by
  rw [comb_labels, comb_labels]

public theorem ScalarChart : SKSharp.MoveScalarChartStatement := by
  intro D hc P _ a b B t hB T hT
  obtain ⟨_, hφ, h₀, h₁⟩ := SKSharp.Heat.CompactRow.trialVarianceClock_properties D hc
  have hgφ : ∀ q : ClockLevel, (trialClockEquiv D hc).symm (varianceMap D q) = q := fun q => by
    rw [← trialClockEquiv_eq D hc]
    exact (trialClockEquiv D hc).symm_apply_apply q
  refine ⟨comb (B.map fun z => (varianceMap D z.1, z.2)), ?_, ?_, ?_⟩
  · exact avoid_mapped (varianceMap D) hφ.monotone t B hB
  · intro z hz
    dsimp only
    have ht1 : t < 1 := hφ.lt_iff_lt.mp (by rw [h₁]; exact lt_trans hz.1 hz.2)
    obtain ⟨hS, hLab⟩ := hT 1 ht1
    have hS' := strict_mapped (.inl a) (.inl b) (varianceMap D) hφ h₀ t z B hB hz.1 hS
    refine ⟨hS'.2, hS'.1, comb_reduced _ _ _ _, ?_⟩
    have hl : (combTree (.inl a) (.inl b) z (B.map fun w => (varianceMap D w.1, w.2))).labels =
        (combTree (.inl a) (.inl b) 1 B).labels := by
      rw [← CompactTree.retime_labels (trialClockEquiv D hc).symm,
        retime_mapped (.inl a) (.inl b) (varianceMap D) _ hgφ B z, labels_mapped]
    exact hl.trans hLab
  · intro z
    exact retime_mapped (.inl a) (.inl b) (varianceMap D) _ hgφ B z

end SKSharp.Move.Proofs
