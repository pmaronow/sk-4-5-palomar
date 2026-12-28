module
public import SX.EarlyLong.Statements.MixedCharts

namespace SKSharp.EarlyLong.Proofs

open SKSharp.Heat
open scoped Classical

variable {X : Type}

mutual
  private theorem tree_labels (keep : X → Prop) (T : CompactTree X) :
      (∀ U : CompactTree X, T.trimKeep keep = some U → U.labels = T.labels.filter keep) ∧
      (T.trimKeep keep = none → T.labels.filter keep = 0) := by
    cases T with
    | leaf A =>
      by_cases hB : A.filter keep = 0
      · have hn : CompactTree.trimKeep keep (CompactTree.leaf A) = none := by
          simp [CompactTree.trimKeep, hB]
        exact ⟨fun U hU => (by rw [hn] at hU; cases hU), fun _ => hB⟩
      · have hs : CompactTree.trimKeep keep (CompactTree.leaf A) =
            some (CompactTree.leaf (A.filter keep)) := by
          simp [CompactTree.trimKeep, hB]
        exact ⟨fun U hU => (by rw [hs] at hU; cases hU; rfl),
          fun hn => (by rw [hs] at hn; cases hn)⟩
    | fork q cs =>
      have hf := forest_labels keep cs
      constructor
      · intro U hU
        simp only [CompactTree.trimKeep] at hU
        generalize hG : CompactForest.trimKeep keep cs = G at hU hf
        cases G with
        | nil => simp at hU
        | cons t ts =>
          cases ts with
          | nil =>
            simp only at hU
            have hEq := Option.some.inj hU
            subst hEq
            show _ = (CompactTree.forestLabels cs).filter keep
            simpa [CompactTree.forestLabels] using hf
          | cons u us =>
            simp only at hU
            have hEq := Option.some.inj hU
            subst hEq
            exact hf
      · intro hU
        simp only [CompactTree.trimKeep] at hU
        generalize hG : CompactForest.trimKeep keep cs = G at hU hf
        cases G with
        | nil =>
          show (CompactTree.forestLabels cs).filter keep = 0
          simpa [CompactTree.forestLabels] using hf.symm
        | cons t ts =>
          cases ts with
          | nil =>
            simp only at hU
            cases hU
          | cons u us =>
            simp only at hU
            cases hU
  termination_by structural T

  private theorem forest_labels (keep : X → Prop) (F : CompactForest X) :
      CompactTree.forestLabels (F.trimKeep keep) = (CompactTree.forestLabels F).filter keep := by
    cases F with
    | nil => simp [CompactForest.trimKeep, CompactTree.forestLabels]
    | cons t ts =>
      have ih := forest_labels keep ts
      simp only [CompactForest.trimKeep]
      cases h : CompactTree.trimKeep keep t with
      | none =>
        have h0 := (tree_labels keep t).2 h
        show CompactTree.forestLabels (CompactForest.trimKeep keep ts) =
          (t.labels + CompactTree.forestLabels ts).filter keep
        rw [ih, Multiset.filter_add, h0, zero_add]
      | some u =>
        have h1 := (tree_labels keep t).1 u h
        show u.labels + CompactTree.forestLabels (CompactForest.trimKeep keep ts) =
          (t.labels + CompactTree.forestLabels ts).filter keep
        rw [h1, ih, Multiset.filter_add]
  termination_by structural F
end

private theorem tree_none_not_mem (keep : X → Prop) (T : CompactTree X)
    (h : T.trimKeep keep = none) (z : X) (hz : keep z) (hm : z ∈ T.labels) : False := by
  have h0 := (tree_labels keep T).2 h
  have hm' : z ∈ T.labels.filter keep := Multiset.mem_filter.2 ⟨hm, hz⟩
  rw [h0] at hm'
  exact Multiset.notMem_zero z hm'

private theorem filter_eq_val (keep : X → Prop) (V : Multiset X) (hV : V.Nodup) (M : Finset X)
    (hsub : ∀ x ∈ M, x ∈ V) (hk : ∀ z, keep z ↔ z ∈ M) : V.filter keep = M.val := by
  apply (Multiset.Nodup.ext (Multiset.Nodup.filter keep hV) M.nodup).2
  intro a
  rw [Multiset.mem_filter, Finset.mem_val, hk]
  exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩

mutual
  private theorem shareLeaf_mem (x y : X) (T : CompactTree X) (h : T.shareLeaf x y) :
      x ∈ T.labels ∧ y ∈ T.labels := by
    cases T with
    | leaf A => exact h
    | fork q cs => exact shareLeafForest_mem x y cs h
  termination_by structural T

  private theorem shareLeafForest_mem (x y : X) (F : CompactForest X)
      (h : CompactTree.shareLeafForest x y F) :
      x ∈ CompactTree.forestLabels F ∧ y ∈ CompactTree.forestLabels F := by
    cases F with
    | nil => exact False.elim h
    | cons t ts =>
      have hh : t.shareLeaf x y ∨ CompactTree.shareLeafForest x y ts := h
      show x ∈ t.labels + CompactTree.forestLabels ts ∧ y ∈ t.labels + CompactTree.forestLabels ts
      rcases hh with h1 | h1
      · have h2 := shareLeaf_mem x y t h1
        exact ⟨Multiset.mem_add.2 (Or.inl h2.1), Multiset.mem_add.2 (Or.inl h2.2)⟩
      · have h2 := shareLeafForest_mem x y ts h1
        exact ⟨Multiset.mem_add.2 (Or.inr h2.1), Multiset.mem_add.2 (Or.inr h2.2)⟩
  termination_by structural F
end

mutual
  private theorem tree_reduced (keep : X → Prop) (T U : CompactTree X)
      (h : T.trimKeep keep = some U) : U.Reduced := by
    cases T with
    | leaf A =>
      by_cases hB : A.filter keep = 0
      · have hn : CompactTree.trimKeep keep (CompactTree.leaf A) = none := by
          simp [CompactTree.trimKeep, hB]
        rw [hn] at h
        cases h
      · have hs : CompactTree.trimKeep keep (CompactTree.leaf A) =
            some (CompactTree.leaf (A.filter keep)) := by
          simp [CompactTree.trimKeep, hB]
        rw [hs] at h
        cases h
        exact hB
    | fork q cs =>
      have hR := forest_reduced keep cs
      simp only [CompactTree.trimKeep] at h
      generalize hG : CompactForest.trimKeep keep cs = G at h hR
      cases G with
      | nil => simp at h
      | cons t ts =>
        cases ts with
        | nil =>
          simp only at h
          have hEq := Option.some.inj h
          subst hEq
          exact hR.1
        | cons u us =>
          simp only at h
          have hEq := Option.some.inj h
          subst hEq
          show 2 ≤ (CompactForest.cons t (CompactForest.cons u us)).length ∧
            CompactTree.ReducedForest (CompactForest.cons t (CompactForest.cons u us))
          refine ⟨?_, hR⟩
          simp only [CompactForest.length]
          omega
  termination_by structural T

  private theorem forest_reduced (keep : X → Prop) (F : CompactForest X) :
      CompactTree.ReducedForest (F.trimKeep keep) := by
    cases F with
    | nil => exact trivial
    | cons t ts =>
      have ih := forest_reduced keep ts
      simp only [CompactForest.trimKeep]
      cases h : CompactTree.trimKeep keep t with
      | none => exact ih
      | some u =>
        show CompactTree.Reduced u ∧ CompactTree.ReducedForest (CompactForest.trimKeep keep ts)
        exact ⟨tree_reduced keep t u h, ih⟩
  termination_by structural F
end

mutual
  private theorem tree_share (keep : X → Prop) (x y : X) (hx : keep x) (hy : keep y)
      (T U : CompactTree X) (h : T.trimKeep keep = some U) :
      T.shareLeaf x y ↔ U.shareLeaf x y := by
    cases T with
    | leaf A =>
      by_cases hB : A.filter keep = 0
      · have hn : CompactTree.trimKeep keep (CompactTree.leaf A) = none := by
          simp [CompactTree.trimKeep, hB]
        rw [hn] at h
        cases h
      · have hs : CompactTree.trimKeep keep (CompactTree.leaf A) =
            some (CompactTree.leaf (A.filter keep)) := by
          simp [CompactTree.trimKeep, hB]
        rw [hs] at h
        cases h
        show (x ∈ A ∧ y ∈ A) ↔ (x ∈ A.filter keep ∧ y ∈ A.filter keep)
        simp [Multiset.mem_filter, hx, hy]
    | fork q cs =>
      have hF := forest_share keep x y hx hy cs
      simp only [CompactTree.trimKeep] at h
      generalize hG : CompactForest.trimKeep keep cs = G at h hF
      cases G with
      | nil => simp at h
      | cons t ts =>
        cases ts with
        | nil =>
          simp only at h
          cases h
          exact hF.trans (by simp [CompactTree.shareLeafForest])
        | cons u us =>
          simp only at h
          cases h
          exact hF
  termination_by structural T

  private theorem forest_share (keep : X → Prop) (x y : X) (hx : keep x) (hy : keep y)
      (F : CompactForest X) :
      CompactTree.shareLeafForest x y F ↔ CompactTree.shareLeafForest x y (F.trimKeep keep) := by
    cases F with
    | nil => simp [CompactForest.trimKeep, CompactTree.shareLeafForest]
    | cons t ts =>
      have ih := forest_share keep x y hx hy ts
      simp only [CompactForest.trimKeep]
      cases h : CompactTree.trimKeep keep t with
      | none =>
        have hf : ¬ t.shareLeaf x y := fun hs =>
          tree_none_not_mem keep t h x hx (shareLeaf_mem x y t hs).1
        show (t.shareLeaf x y ∨ CompactTree.shareLeafForest x y ts) ↔
          CompactTree.shareLeafForest x y (CompactForest.trimKeep keep ts)
        exact (or_iff_right hf).trans ih
      | some u =>
        show (t.shareLeaf x y ∨ CompactTree.shareLeafForest x y ts) ↔
          (u.shareLeaf x y ∨ CompactTree.shareLeafForest x y (CompactForest.trimKeep keep ts))
        exact or_congr (tree_share keep x y hx hy t u h) ih
  termination_by structural F
end

mutual
  private theorem tree_level (keep : X → Prop) (x y : X) (hx : keep x) (hy : keep y)
      (T U : CompactTree X) (h : T.trimKeep keep = some U)
      (hxT : x ∈ T.labels) (hyT : y ∈ T.labels) :
      T.sharedLevel x y = U.sharedLevel x y := by
    cases T with
    | leaf A =>
      by_cases hB : A.filter keep = 0
      · have hn : CompactTree.trimKeep keep (CompactTree.leaf A) = none := by
          simp [CompactTree.trimKeep, hB]
        rw [hn] at h
        cases h
      · have hs : CompactTree.trimKeep keep (CompactTree.leaf A) =
            some (CompactTree.leaf (A.filter keep)) := by
          simp [CompactTree.trimKeep, hB]
        rw [hs] at h
        cases h
        rfl
    | fork q cs =>
      have hF := forest_level keep x y hx hy q cs
      have hL := forest_labels keep cs
      simp only [CompactTree.trimKeep] at h
      generalize hG : CompactForest.trimKeep keep cs = G at h hF hL
      cases G with
      | nil => simp at h
      | cons t ts =>
        cases ts with
        | nil =>
          simp only at h
          have hEq := Option.some.inj h
          subst hEq
          have hxt : x ∈ t.labels := by
            have h' : x ∈ (CompactTree.forestLabels cs).filter keep :=
              Multiset.mem_filter.2 ⟨hxT, hx⟩
            rw [← hL] at h'
            simpa [CompactTree.forestLabels] using h'
          have hyt : y ∈ t.labels := by
            have h' : y ∈ (CompactTree.forestLabels cs).filter keep :=
              Multiset.mem_filter.2 ⟨hyT, hy⟩
            rw [← hL] at h'
            simpa [CompactTree.forestLabels] using h'
          show CompactTree.sharedLevelForest x y q cs = t.sharedLevel x y
          rw [hF]
          simp only [CompactTree.sharedLevelForest, hxt, hyt, and_self, ↓reduceIte]
        | cons u us =>
          simp only at h
          cases h
          exact hF
  termination_by structural T

  private theorem forest_level (keep : X → Prop) (x y : X) (hx : keep x) (hy : keep y)
      (q : ClockLevel) (F : CompactForest X) :
      CompactTree.sharedLevelForest x y q F =
        CompactTree.sharedLevelForest x y q (F.trimKeep keep) := by
    cases F with
    | nil => simp [CompactForest.trimKeep, CompactTree.sharedLevelForest]
    | cons t ts =>
      have ih := forest_level keep x y hx hy q ts
      simp only [CompactForest.trimKeep]
      cases h : CompactTree.trimKeep keep t with
      | none =>
        have hf : ¬ (x ∈ t.labels ∧ y ∈ t.labels) := fun hm =>
          tree_none_not_mem keep t h x hx hm.1
        simp only [CompactTree.sharedLevelForest, hf, ↓reduceIte]
        exact ih
      | some u =>
        have h1 := (tree_labels keep t).1 u h
        have hmem : ∀ z, keep z → (z ∈ u.labels ↔ z ∈ t.labels) := fun z hz => by
          rw [h1, Multiset.mem_filter]
          exact ⟨fun h' => h'.1, fun h' => ⟨h', hz⟩⟩
        by_cases hm : x ∈ t.labels ∧ y ∈ t.labels
        · have hu : x ∈ u.labels ∧ y ∈ u.labels := ⟨(hmem x hx).2 hm.1, (hmem y hy).2 hm.2⟩
          simp only [CompactTree.sharedLevelForest, hm, hu, and_self, ↓reduceIte]
          exact tree_level keep x y hx hy t u h hm.1 hm.2
        · have hu : ¬ (x ∈ u.labels ∧ y ∈ u.labels) := fun h' =>
            hm ⟨(hmem x hx).1 h'.1, (hmem y hy).1 h'.2⟩
          simp only [CompactTree.sharedLevelForest, hm, hu, ↓reduceIte]
          exact ih
  termination_by structural F
end

public theorem MixedSymbolic : SKSharp.EL.MixedSymbolicStatement := by
  unfold SKSharp.EL.MixedSymbolicStatement
  intro V hV M hM hsub
  obtain ⟨x0, hx0⟩ := hM
  have hx0V : x0 ∈ V.labels := hsub x0 hx0
  have hsome : ∃ T, V.trimKeep (fun z => z ∈ M) = some T := by
    cases h : V.trimKeep (fun z => z ∈ M) with
    | none => exact (tree_none_not_mem _ V h x0 hx0 hx0V).elim
    | some T => exact ⟨T, rfl⟩
  obtain ⟨T, hT⟩ := hsome
  refine ⟨T, ⟨hT, tree_reduced _ V T hT, ?_, ?_⟩⟩
  · rw [(tree_labels (fun z => z ∈ M) V).1 T hT]
    exact filter_eq_val _ V.labels hV M hsub (fun _ => Iff.rfl)
  · intro x hx y hy
    exact ⟨tree_share (fun z => z ∈ M) x y hx hy V T hT,
      tree_level (fun z => z ∈ M) x y hx hy V T hT (hsub x hx) (hsub y hy)⟩

end SKSharp.EarlyLong.Proofs
