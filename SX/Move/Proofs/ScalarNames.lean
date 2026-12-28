module
public import SX.Move.Statements.Strict
public import KSitesScalarMask
public import ShortMixedRelabel
public import SitesInsideOrder
public import SitesNative
public import SpineOrder
public import ShortThermalTreeNames

namespace SKSharp.Move.Proofs

open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Scalar
open SKSharp.Heat.MarkedNames (Name mark active active_original active_mark)
open scoped Classical

private theorem moveRename_injective {P : Type} (π : Equiv.Perm ℕ) :
    Function.Injective (SKSharp.moveRename (P := P) π) := by
  intro x y h
  rcases x with x | ⟨i, c⟩ <;> rcases y with y | ⟨j, d⟩ <;>
    simp_all [SKSharp.moveRename]

private theorem active_map_eq {P : Type} [Fintype P] (π : Equiv.Perm ℕ) (A : Finset ℕ) :
    (active (O := P) A).map ⟨SKSharp.moveRename (P := P) π, moveRename_injective π⟩ =
      active (O := P) (A.map π.toEmbedding) := by
  ext y
  rcases y with o | ⟨j, c⟩
  · constructor
    · intro _
      exact active_original _ o
    · intro _
      exact Finset.mem_map.mpr ⟨Sum.inl o, active_original A o, rfl⟩
  · constructor
    · intro h
      obtain ⟨a, ha, hfa⟩ := Finset.mem_map.mp h
      rcases a with o | ⟨k, d⟩
      · simp [SKSharp.moveRename] at hfa
      · have hkj : π k = j ∧ d = c := by
          simpa [SKSharp.moveRename] using hfa
        have hk : k ∈ A := (active_mark (O := P) A k d).mp ha
        exact (active_mark (O := P) _ j c).mpr (Finset.mem_map.mpr ⟨k, hk, hkj.1⟩)
    · intro h
      obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp ((active_mark (O := P) _ j c).mp h)
      refine Finset.mem_map.mpr ⟨Sum.inr (k, c), (active_mark (O := P) A k c).mpr hk, ?_⟩
      show (Sum.inr (π k, c) : P ⊕ (ℕ × Bool)) = Sum.inr (j, c)
      rw [show π k = j from hkj]

private theorem labels_single {P : Type} [Fintype P] (π : Equiv.Perm ℕ) (i : ℕ) :
    (active (O := P) {i}).val.map (SKSharp.moveRename (P := P) π) =
      (active (O := P) {π i}).val := by
  calc (active (O := P) {i}).val.map (SKSharp.moveRename (P := P) π)
      = ((active (O := P) {i}).map ⟨SKSharp.moveRename (P := P) π, moveRename_injective π⟩).val :=
        (Finset.map_val (⟨SKSharp.moveRename (P := P) π, moveRename_injective π⟩ : Name P ↪ Name P)
          (active (O := P) {i})).symm
    _ = (active (O := P) (({i} : Finset ℕ).map π.toEmbedding)).val := by
        rw [active_map_eq]
    _ = (active (O := P) {π i}).val := by
        rw [Finset.map_singleton]
        rfl

private theorem labels_pair {P : Type} [Fintype P] (π : Equiv.Perm ℕ) (i l : ℕ) :
    (active (O := P) {i, l}).val.map (SKSharp.moveRename (P := P) π) =
      (active (O := P) {π i, π l}).val := by
  calc (active (O := P) {i, l}).val.map (SKSharp.moveRename (P := P) π)
      = ((active (O := P) {i, l}).map ⟨SKSharp.moveRename (P := P) π, moveRename_injective π⟩).val :=
        (Finset.map_val (⟨SKSharp.moveRename (P := P) π, moveRename_injective π⟩ : Name P ↪ Name P)
          (active (O := P) {i, l})).symm
    _ = (active (O := P) (({i, l} : Finset ℕ).map π.toEmbedding)).val := by
        rw [active_map_eq]
    _ = (active (O := P) {π i, π l}).val := by
        rw [Finset.map_insert, Finset.map_singleton]
        rfl

mutual

  private theorem retime_rename_tree {X Y : Type} (g : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel)
      (e : X → Y) (T : CompactTree X) :
      (T.rename e).retimeClocks g = (T.retimeClocks g).rename e := by
    cases T with
    | leaf A => rfl
    | fork q ts => simp only [CompactTree.rename, CompactTree.retimeClocks, retime_rename_forest g e ts]
  private theorem retime_rename_forest {X Y : Type} (g : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel)
      (e : X → Y) (ts : CompactForest X) :
      (ts.rename e).retimeClocks g = (ts.retimeClocks g).rename e := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.rename, CompactForest.retimeClocks, retime_rename_tree g e t,
        retime_rename_forest g e ts]
end

private theorem scalarCovariance_comp {X Y : Type} (β : ℝ) (μ : Paper.ParisiMeasure)
    (e : X → Y) (kA kB : Y → Bool) (T : CompactTree X) :
    scalarCovariance β μ kA kB (T.rename e) = scalarCovariance β μ (kA ∘ e) (kB ∘ e) T := by
  unfold scalarCovariance
  simp only [scalarSelected_rename]
  rfl

private theorem keep_pair_comp {P : Type} (π : Equiv.Perm ℕ) (a b : P) :
    keepPair (Sum.inl a : Name P) (Sum.inl b) ∘ SKSharp.moveRename (P := P) π =
      keepPair (Sum.inl a) (Sum.inl b) :=
  keepPair_rename (SKSharp.moveRename (P := P) π) (moveRename_injective π) (Sum.inl a) (Sum.inl b)

private theorem keep_mark_comp {P : Type} (π : Equiv.Perm ℕ) (i : ℕ) :
    keepPair (mark (O := P) (π i) false) (mark (π i) true) ∘ SKSharp.moveRename (P := P) π =
      keepPair (mark (O := P) i false) (mark i true) :=
  keepPair_rename (SKSharp.moveRename (P := P) π) (moveRename_injective π)
    (mark i false) (mark i true)

private theorem single_case {m : ℕ} {P : Type} [Fintype P] (Q : CompactRow m)
    (μ : Paper.ParisiMeasure) (a b : P) (hab : a ≠ b) (π : Equiv.Perm ℕ)
    (U : CompactTree (Name P)) (hU : U.orderedForks) (i : ℕ)
    (hl : U.labels = (active (O := P) {i}).val) :
    scalarFactor Q μ (pair a b) {i} U =
      scalarFactor Q μ (pair a b) {π i} (U.rename (SKSharp.moveRename (P := P) π)) := by
  have hT : U.forward 0 := Sites.forward 0 U (Deletion.from_strict hU)
  have hT' : (U.rename (SKSharp.moveRename (P := P) π)).forward 0 :=
    Sites.forward_rename (SKSharp.moveRename (P := P) π) U 0 hT
  have hl' : (U.rename (SKSharp.moveRename (P := P) π)).labels = (active (O := P) {π i}).val := by
    rw [CompactTree.rename_labels, hl]
    exact labels_single π i
  rw [scalarFactor_one_selected Q μ a b hab i U hT hl,
    scalarFactor_one_selected Q μ a b hab (π i) (U.rename (SKSharp.moveRename (P := P) π)) hT' hl',
    retime_rename_tree, scalarCovariance_comp, keep_pair_comp π a b, keep_mark_comp π i]

private theorem pair_case {m : ℕ} {P : Type} [Fintype P] (Q : CompactRow m)
    (μ : Paper.ParisiMeasure) (a b : P) (hab : a ≠ b) (π : Equiv.Perm ℕ)
    (U : CompactTree (Name P)) (hU : U.orderedForks) (i l : ℕ) (hil : i ≠ l)
    (hl : U.labels = (active (O := P) {i, l}).val) :
    scalarFactor Q μ (pair a b) {i, l} U =
      scalarFactor Q μ (pair a b) {π i, π l} (U.rename (SKSharp.moveRename (P := P) π)) := by
  have hT : U.forward 0 := Sites.forward 0 U (Deletion.from_strict hU)
  have hT' : (U.rename (SKSharp.moveRename (P := P) π)).forward 0 :=
    Sites.forward_rename (SKSharp.moveRename (P := P) π) U 0 hT
  have hl' : (U.rename (SKSharp.moveRename (P := P) π)).labels =
      (active (O := P) {π i, π l}).val := by
    rw [CompactTree.rename_labels, hl]
    exact labels_pair π i l
  have hne : π i ≠ π l := fun h => hil (π.injective h)
  rw [scalarFactor_two_selected Q μ a b hab i l hil U hT hl,
    scalarFactor_two_selected Q μ a b hab (π i) (π l) hne (U.rename (SKSharp.moveRename (P := P) π)) hT' hl',
    retime_rename_tree, scalarThreeConnected_rename, keep_pair_comp π a b,
    keep_mark_comp π i, keep_mark_comp π l]

public theorem ScalarNames : SKSharp.MoveScalarNamesStatement := by
  unfold SKSharp.MoveScalarNamesStatement
  intro D m Q P _ a b hab π U hU i
  exact ⟨fun hl => single_case Q D.profile.val a b hab π U hU i hl,
    fun l hil hl => pair_case Q D.profile.val a b hab π U hU i l hil hl⟩

end SKSharp.Move.Proofs
