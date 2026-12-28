module
public import PlacementDomain

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable {w : CompactWeights} [IsFiniteMeasure w.free] {A M : ℝ}
  {F G : Times → ℝ}

variable {l : List (X × ClockLevel)} {R : Route X}

variable {σ τ : Times} {I J : Finset ClockLevel}

def SameOrder (σ τ : Times) (I : Finset ClockLevel) : Prop :=
  ∀ p ∈ I, ∀ q ∈ I, (σ p < σ q ↔ τ p < τ q)

theorem SameOrder.subset (h : SameOrder σ τ I) (hs : J⊆I) : SameOrder σ τ J :=
  fun p hp q hq => h p (hs hp) q (hs hq)

mutual
  theorem strict_congr (a : ClockLevel) (T : CompactTree X)
      (he : SameOrder σ τ (insert a T.forkNodes)) :
      StrictAt (σ a) (T.retimeClocks σ) ↔ StrictAt (τ a) (T.retimeClocks τ) := by
    cases T with
    | leaf _ => simp [CompactTree.retimeClocks]
    | fork p cs =>
      rw [forkNodes] at he
      have h := he a (Finset.mem_insert_self ..) p (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
      exact by simp only [CompactTree.retimeClocks,strict_fork,h,strict_forest_congr p cs
        (he.subset (Finset.subset_insert ..))]
  termination_by structural T

  theorem strict_forest_congr (a : ClockLevel) (cs : CompactForest X)
      (he : SameOrder σ τ (insert a (forestForkNodes cs))) :
      orderedForest (σ a) (cs.retimeClocks σ) ↔ orderedForest (τ a) (cs.retimeClocks τ) := by
    cases cs with
    | nil => rfl
    | cons T cs =>
      rw [forestForkNodes] at he
      rw [CompactForest.retimeClocks,CompactForest.retimeClocks,ordered_cons,ordered_cons]
      exact and_congr (strict_congr a T (he.subset (Finset.insert_subset_insert a Finset.subset_union_left)))
        (strict_forest_congr a cs (he.subset (Finset.insert_subset_insert a Finset.subset_union_right)))
  termination_by structural cs
end

def Outside (I : Finset ClockLevel) (σ τ : Times) (q : ClockLevel) : Prop :=
  σ q=τ q ∧ ∀ p∈I, σ p=τ p ∨ (σ q < σ p ∧ τ q < τ p) ∨ (σ p < σ q ∧ τ p < τ q)

theorem Outside.comp (h : Outside I σ τ q) (hp : p∈I) :
    (σ q < σ p ↔ τ q < τ p) ∧ (σ p < σ q ↔ τ p < τ q) := by
  rcases h.2 p hp with he|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [he,h.1]; exact ⟨Iff.rfl,Iff.rfl⟩
  · exact ⟨iff_of_true h₁ h₂,iff_of_false h₁.not_gt h₂.not_gt⟩
  exact ⟨iff_of_false h₁.not_gt h₂.not_gt,iff_of_true h₁ h₂⟩

theorem SameOrder.extend (h : SameOrder σ τ I)
    (he : ∀ q∈J, q∉I → Outside I σ τ q) : SameOrder σ τ J := by
  intro p hp q hq
  by_cases h₁ : p∈I
  · by_cases h₂ : q∈I
    · exact h _ h₁ _ h₂
    exact ((he _ hq h₂).comp h₁).2
  by_cases h₂ : q∈I
  · exact ((he _ hp h₁).comp h₂).1
  rw [(he _ hp h₁).1,(he _ hq h₂).1]

theorem order_mask (hr : R∈routes a l T)
    (ho : SameOrder σ τ (insert a T.forkNodes))
    (he : ∀ q∈R.freeSlots, Outside (insert a T.forkNodes) σ τ q) :
    StrictAt (σ a) (R.tree.retimeClocks σ) ↔ StrictAt (τ a) (R.tree.retimeClocks τ) := by
  apply strict_congr
  refine ho.extend (fun q hq hn => he _ ?_)
  simp only [Finset.mem_insert,not_or] at hn
  exact ((route_has_slot hr q).mp ((Finset.mem_insert.mp hq).resolve_left hn.1)).resolve_right hn.2

end
end SKSharp.Heat.Placement
