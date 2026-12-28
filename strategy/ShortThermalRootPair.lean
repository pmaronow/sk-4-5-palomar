module
public import ShortThermalExactIncidence
public import ShortThermalNamedLaw

@[expose] public section

open Multiset MeasureTheory SKSharp.Heat QuantitativeFollowup QuantitativePaper
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

variable {X : Type}

theorem CompactTree.shareLeaf_mem {T : CompactTree X} {x y : X} :
    T.shareLeaf x y → x ∈ T.labels ∧ y ∈ T.labels := by
  induction T using CompactTree.rec (motive_2 := fun ts =>
      CompactTree.shareLeafForest x y ts → x ∈ CompactTree.forestLabels ts ∧ y ∈ CompactTree.forestLabels ts) with
  | leaf A => exact id
  | fork q ts ih => exact ih
  | nil h => exact False.elim h
  | cons t ts ih₁ ih₂ h =>
    rcases h with h|h
    · exact ⟨Multiset.mem_add.mpr (.inl (ih₁ h).1),Multiset.mem_add.mpr (.inl (ih₁ h).2)⟩
    · exact ⟨Multiset.mem_add.mpr (.inr (ih₂ h).1),Multiset.mem_add.mpr (.inr (ih₂ h).2)⟩

theorem indexedFork_pair_separate {k : ℕ} (T : Fin k → CompactTree X) (p : ClockLevel) (x y : X)
    (h : ∀ i, ¬(x ∈ (T i).labels ∧ y ∈ (T i).labels)) :
    ¬(indexedFork p T).shareLeaf x y ∧ (indexedFork p T).sharedLevel x y = p := by
  induction k with
  | zero => exact ⟨fun h => h.elim,rfl⟩
  | succ k ih =>
    have he := ih (fun i => T i.succ) (fun i => h i.succ)
    refine ⟨?_,?_⟩
    · change ¬(CompactTree.shareLeaf x y (T 0) ∨
        CompactTree.shareLeafForest x y (indexedForest (fun i : Fin k => T i.succ)))
      exact not_or_intro (fun hm => h 0 (CompactTree.shareLeaf_mem hm)) he.1
    · change (if x ∈ (T 0).labels ∧ y ∈ (T 0).labels then (T 0).sharedLevel x y else
        CompactTree.sharedLevelForest x y p (indexedForest (fun i : Fin k => T i.succ))) = p
      exact (ite_eq_right (h 0)).trans he.2

theorem armAttachment_labels (old x : X) (U : Option ClockLevel) :
    (armAttachment old x U).labels = x ::ₘ old ::ₘ 0 := by
  cases U with
  | none => rfl
  | some u =>
    simp only [armAttachment,CompactTree.branchAt,CompactTree.twig,CompactTree.labels,
      CompactTree.forestLabels,add_zero,Multiset.cons_add,zero_add]
    exact Multiset.cons_swap _ _ _

theorem namedEval_fork_append_empty {n : ℕ} (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (p : ClockLevel) (T : CompactForest X)
    (hn : (CompactTree.forestLabels T).Nodup) (F : (X → Configuration n) → ℝ) :
    (CompactTree.fork p T).namedEval D μ s F =
      (CompactTree.fork p (T.append (.cons (.leaf 0) .nil))).namedEval D μ s F := by
  apply CompactTree.namedEval_congr_of_labels D μ s (CompactTree.fork p T)
    (CompactTree.fork p (T.append (.cons (.leaf 0) .nil))) F hn
  · simp [CompactTree.labels,Spine.append_labels,CompactTree.forestLabels]
  · intro G z
    have h := conditionalTensor_prune D μ G 0 p T .nil (.leaf 0) (fun _ hx => by
      exact False.elim (Multiset.notMem_zero _ hx)) z
    simpa only [CompactForest.append_nil] using h.symm

end
end SKSharp.Thermal
