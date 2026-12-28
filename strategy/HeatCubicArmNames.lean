module
public import HeatCubicIndexedFork
public import HeatSharedChild
public import KIndexedRetainedRun
public import EnergySpineNamedPlacement

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Scalar CompactShape CompactTree Spine

variable {X : Type} {k : ℕ}

theorem indexedForest_label_count (T : Fin k → CompactTree X) (x : X) :
    (forestLabels (indexedForest T)).count x=∑ i,(T i).labels.count x := by
  induction k with
  | zero => simp only [indexedForest,forestLabels,count_zero,Finset.univ_eq_empty,Finset.sum_empty]
  | succ k ih => rw [indexedForest,forestLabels,Multiset.count_add,ih,Fin.sum_univ_succ]

theorem unique_child_index (T : Fin k → CompactTree X) (h : (forestLabels (indexedForest T)).Nodup)
    {x : X} {i j : Fin k} (hi : x∈(T i).labels) (hj : x∈(T j).labels) : i=j := by
  by_contra hne
  have h₀ := Multiset.nodup_iff_count_le_one.mp h x
  rw [indexedForest_label_count] at h₀
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i,j} : Finset (Fin k)))
    (f := fun u => (T u).labels.count x) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne),Finset.sum_singleton] at h₁
  have hI := Multiset.count_pos.mpr hi
  have hJ := Multiset.count_pos.mpr hj
  omega

def activeChild (T : Fin k → CompactTree X) (x : X) : Option (Fin k) :=
  if h : ∃ i,x∈(T i).labels then some h.choose else none

theorem activeChild_none (T : Fin k → CompactTree X) (x : X) :
    activeChild T x=none ↔ x∉forestLabels (indexedForest T) := by
  rw [mem_indexedForest_labels]
  unfold activeChild
  split <;> simp_all

theorem activeChild_some (T : Fin k → CompactTree X) (h : (forestLabels (indexedForest T)).Nodup)
    (x : X) (i : Fin k) : activeChild T x=some i ↔ x∈(T i).labels := by
  unfold activeChild
  by_cases he : ∃ j,x∈(T j).labels
  · rw [dite_eq_left he,Option.some_inj]
    exact ⟨fun h => h ▸ he.choose_spec,fun hi => unique_child_index T h he.choose_spec hi⟩
  · rw [dite_eq_right he]
    simp only [reduceCtorEq,false_iff]
    exact fun hi => he ⟨i,hi⟩

theorem activeChild_of_split_away (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (h : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    {x y : X} (hp : (S.plug (.fork p (indexedForest T))).sharedLevel x y≠p)
    {i j : Fin k} (hi : activeChild T x=some i) (hj : activeChild T y=some j) :
    i=j := by
  have hT : (forestLabels (indexedForest T)).Nodup := by
    rw [Spine.plug_labels,Multiset.nodup_add] at h
    exact h.2.1
  have hx := (activeChild_some T hT x i).mp hi
  have hy := (activeChild_some T hT y j).mp hj
  have hx' : x∈(CompactTree.fork p (indexedForest T)).labels := (mem_indexedForest_labels T x).mpr ⟨i,hx⟩
  have hy' : y∈(CompactTree.fork p (indexedForest T)).labels := (mem_indexedForest_labels T y).mpr ⟨j,hy⟩
  by_contra hne
  apply hp
  rw [S.level_in_plug (.fork p (indexedForest T)) h hx' hy']
  apply CompactForest.noSameChild_level (indexedForest T) p x y
  have hContains : ∀ U∈(indexedForest T).trees,∃ u,T u=U := by
    clear h hi hj hx hy hx' hy' hp hT hne i j
    induction k with
    | zero => intro _ h; cases h
    | succ k ih =>
      intro U hU
      change U∈T 0::(indexedForest fun i : Fin k => T i.succ).trees at hU
      rcases List.mem_cons.mp hU with hU|hU
      · exact ⟨0,hU.symm⟩
      · obtain ⟨u,hu⟩ := ih _ U hU
        exact ⟨u.succ,hu⟩
  intro U hU hxy
  obtain ⟨r,rfl⟩ := hContains U hU
  exact hne ((unique_child_index T hT hx hxy.1).trans (unique_child_index T hT hxy.2 hy))

variable (D : Trial)

def forkChildOutcome : {k : ℕ} → (T : Fin k → CompactTree X) →
    ForkOutcome D.N (indexedForest T) → (i : Fin k) → ForkChild D (T i)
  | 0, _, _, i => i.elim0
  | _+1, T, z, i => Fin.cases z.1 (forkChildOutcome (fun j => T j.succ) z.2) i

theorem occurs_forkChildOutcome (T : Fin k → CompactTree X) (z : ForkOutcome D.N (indexedForest T))
    (i : Fin k) (x : X) (v : Configuration D.N)
    (h : occurs x v (shapeOf (T i)).1 (forkChildOutcome D T z i)) :
    occursForest x v (forestShapeOf (indexedForest T)).1 z := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl
    · exact fun h => Or.inr (ih _ _ j h)

theorem indexedChild_readName (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (x : X) (i : Fin k) (hx : x∈(T i).labels)
    (z : Sample D × (SideOutcome D.N S × ForkOutcome D.N (indexedForest T))) :
    readName (S.continuationShape (.fork p (indexedForest T)))
      (S.readPhysicalFork D p (indexedForest T) z) x =
      readName (shapeOf (T i)).1 (forkChildOutcome D T z.2.2 i) x := by
  let U := (shapeOf (T i)).1
  let v := forkChildOutcome D T z.2.2 i
  have hX : x∈shapeLabels U := by rw [← labels_realize U (shapeOf (T i)).2,realize_shapeOf]; exact hx
  obtain ⟨ξ,hξ⟩ := occurs_exists x U v hX
  have hF := occurs_forkChildOutcome D T z.2.2 i x ξ hξ
  have hF' : occurs x ξ (S.continuationShape (.fork p (indexedForest T)))
      (S.readPhysicalFork D p (indexedForest T) z) := Or.inr (Or.inl hF)
  have hN' : (shapeLabels (S.continuationShape (.fork p (indexedForest T)))).Nodup := by
    rw [S.continuationShape_labels]
    exact hN
  have hChild : (shapeLabels U).Nodup := by
    rw [←labels_realize U (shapeOf (T i)).2,realize_shapeOf]
    rw [Spine.plug_labels,Multiset.nodup_add] at hN
    have hC := hN.2.1
    have hsub : (T i).labels≤forestLabels (indexedForest T) := by
      apply Multiset.le_iff_count.mpr
      intro x
      rw [indexedForest_label_count]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le ((T j).labels.count x)) (Finset.mem_univ i)
    exact Multiset.nodup_of_le hsub hC
  exact (readName_of_occurs _ _ _ (Multiset.nodup_iff_count_le_one.mp hN' x) hF').trans
    (readName_of_occurs _ _ _ (Multiset.nodup_iff_count_le_one.mp hChild x) hξ).symm

end
end SKSharp.Heat.Cubic
