module
public import ShortMixedPrefixRetime
public import ShortMixedProjectedRun
public import PlacementIndexed
public import HeatCubicArmNames
public import KSpineOutsideTrim

@[expose] public section

open MeasureTheory Set Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree CompactShape SKSharp.Scalar Thermal
variable {X : Type}

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

mutual
  theorem CompactTree.trimKeep_forkNodes (keep : X → Prop) (T U : CompactTree X)
      (h : T.trimKeep keep=some U) : U.forkNodes⊆T.forkNodes := by
    cases T with
    | leaf A =>
      simp only [CompactTree.trimKeep] at h
      split_ifs at h
      obtain rfl := Option.some.inj h
      exact Finset.empty_subset _
    | fork q P =>
      have hP := P.trimKeep_forkNodes keep
      rw [CompactTree.trimKeep] at h
      cases hQ : P.trimKeep keep with
      | nil => simp [hQ] at h
      | cons V R =>
        rw [hQ] at h hP
        cases R with
        | nil =>
          obtain rfl := Option.some.inj h
          exact Finset.subset_union_left.trans (hP.trans (Finset.subset_insert _ _))
        | cons W R =>
          obtain rfl := Option.some.inj h
          exact Finset.insert_subset_insert _ hP
  termination_by structural T
  theorem CompactForest.trimKeep_forkNodes (P : CompactForest X) (keep : X → Prop) :
      forestForkNodes (P.trimKeep keep)⊆forestForkNodes P := by
    cases P with
    | nil => rfl
    | cons T P =>
      rw [CompactForest.trimKeep]
      cases hT : T.trimKeep keep with
      | none => exact (P.trimKeep_forkNodes keep).trans Finset.subset_union_right
      | some U => exact Finset.union_subset_union (T.trimKeep_forkNodes keep U hT) (P.trimKeep_forkNodes keep)
  termination_by structural P
end

theorem Spine.trimSide_excludesClock (S : Spine X) (keep : X → Prop) {q : ClockLevel} (hS : S.excludesClock q) :
    (S.trimSide keep).excludesClock q := by
  induction S with
  | hole => trivial
  | fork p L S R ih =>
    rw [Spine.trimSide]
    split_ifs
    · exact ih hS.2.2.1
    · exact ⟨hS.1,fun h => hS.2.1 (L.trimKeep_forkNodes keep h),ih hS.2.2.1,
        fun h => hS.2.2.2 (R.trimKeep_forkNodes keep h)⟩

theorem Spine.notMem_plug_forkNodes (S : Spine X) (T : CompactTree X) {q : ClockLevel}
    (hS : S.excludesClock q) (hT : q∉T.forkNodes) : q∉(S.plug T).forkNodes := by
  induction S with
  | hole => exact hT
  | fork p L S R ih =>
    simp only [Spine.plug,CompactTree.forkNodes,CompactForest.forkNodes_append,CompactTree.forestForkNodes,
      Finset.mem_insert,Finset.mem_union,not_or]
    exact ⟨hS.1,hS.2.1,ih hS.2.2.1,hS.2.2.2⟩

namespace Placement

theorem indexedForest_trim_one {n : ℕ} (B : Fin n → CompactTree X) (j : Fin n)
    (keep : X → Prop) (U : CompactTree X) (hU : (B j).trimKeep keep=some U)
    (hNo : ∀ k, k≠j → ∀ x∈(B k).labels,¬keep x) :
    (indexedForest B).trimKeep keep=.cons U .nil := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      have hT : ∀ x∈forestLabels (indexedForest (fun k : Fin n => B k.succ)), ¬keep x := by
        intro x hx
        obtain ⟨k,hk⟩ := (mem_indexedForest_labels _ _).mp hx
        exact hNo k.succ (Fin.succ_ne_zero _) x hk
      rw [indexedForest,CompactForest.trimKeep,hU,CompactForest.trimKeep_eq_nil_of_none_kept _ _ hT]
    | succ j =>
      have h₀ := CompactTree.trimKeep_eq_none_of_none_kept keep (B 0) (hNo 0 (Ne.symm (Fin.succ_ne_zero j)))
      rw [indexedForest,CompactForest.trimKeep,h₀]
      exact ih (fun k => B k.succ) j hU (fun k hk => hNo k.succ ((Fin.succ_injective _).ne hk))

theorem indexed_single_anchor {n : ℕ} (B : Fin n → CompactTree X) (keep : X → Prop)
    (hN : (forestLabels (indexedForest B)).Nodup)
    (hUnique : ∀ i j : Fin n, (∃ x∈(B i).labels,keep x) → (∃ x∈(B j).labels,keep x) → i=j)
    (x₀ : X) (hx₀ : x₀∈forestLabels (indexedForest B)) :
    ∃ (j : Fin n) (a : X), a∈(B j).labels ∧
      ∀ k, k≠j → ∀ x∈(B k).labels,¬(keep x ∨ x=a) := by
  have hNd (i j : Fin n) (hij : i≠j) (x : X) (hx : x∈(B i).labels) (hy : x∈(B j).labels) : False :=
    hij (Cubic.unique_child_index B hN hx hy)
  by_cases h : ∃ j : Fin n, ∃ x∈(B j).labels,keep x
  · obtain ⟨j,a,ha,hka⟩ := h
    refine ⟨j,a,ha,?_⟩
    intro k hk x hx he
    rcases he with hxx|he
    · exact hk (hUnique k j ⟨x,hx,hxx⟩ ⟨a,ha,hka⟩)
    · exact hNd k j hk a (he ▸ hx) ha
  · obtain ⟨j,hj⟩ := (mem_indexedForest_labels B x₀).mp hx₀
    refine ⟨j,x₀,hj,?_⟩
    intro k hk x hx he
    rcases he with hxx|he
    · exact h ⟨k,x,hx,hxx⟩
    · exact hNd k j hk x₀ (he ▸ hx) hj

theorem trim_late_anchor {n : ℕ} (B : Fin n → CompactTree X) (S : Spine X) (q : ClockLevel)
    (hS : S.excludesClock q) (hOff : ∀ j, q∉(B j).forkNodes) (keep : X → Prop)
    (hN : (forestLabels (indexedForest B)).Nodup)
    (hUnique : ∀ i j : Fin n, (∃ x∈(B i).labels,keep x) → (∃ x∈(B j).labels,keep x) → i=j)
    (x₀ : X) (hx₀ : x₀∈forestLabels (indexedForest B)) :
    ∃ (a : X) (j : Fin n) (U : CompactTree X), a∈(B j).labels ∧ q∉U.forkNodes ∧
      (S.plug (.fork q (indexedForest B))).trimKeep (fun x => keep x∨x=a)=some U := by
  obtain ⟨j,a,ha,hNo⟩ := indexed_single_anchor B keep hN hUnique x₀ hx₀
  let K (x : X) := keep x∨x=a
  obtain ⟨V,hV⟩ := Sites.keep_member K a (Or.inr rfl) (B j) ha
  have ht : (.fork q (indexedForest B) : CompactTree X).trimKeep K=some V := by
    rw [CompactTree.trimKeep,indexedForest_trim_one B j K V hV hNo]
  exact ⟨a,j,(S.trimSide K).plug V,ha,(S.trimSide K).notMem_plug_forkNodes V
    (S.trimSide_excludesClock K hS) (fun h => hOff j ((B j).trimKeep_forkNodes K V hV h)),
    S.trim_side_plug K _ _ ht⟩

end Placement

end
end SKSharp.Heat
