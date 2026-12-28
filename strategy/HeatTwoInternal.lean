module
public import HeatTwoProjection
public import HeatTwoChange
public import HeatCubicTemplateMove
public import KSitesMovingGeometry

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal InnerProductSpace

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {I X : Type} {k : ℕ} (D : Trial)

open SKSharp.Scalar

variable {S : Spine X} {p p' : Level} {T : Fin k → CompactTree X} {x y : X} {r : Fin k}

theorem forest_nodup (h : (S.plug (.fork p (indexedForest T))).labels.Nodup) :
    (forestLabels (indexedForest T)).Nodup := by
  rw [Spine.plug_labels,Multiset.nodup_add] at h
  exact h.2.1

theorem child_nodup (h : (forestLabels (indexedForest T)).Nodup) (r : Fin k) :
    (T r).labels.Nodup := by
  refine Multiset.nodup_iff_count_le_one.mpr fun z => ?_
  have h₀ := Multiset.nodup_iff_count_le_one.mp h z
  rw [indexedForest_label_count] at h₀
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans h₀

theorem indexed_share (T : Fin k → CompactTree X) (x y : X) :
    shareLeafForest x y (indexedForest T) ↔ ∃ i, (T i).shareLeaf x y := by
  induction k with
  | zero => simp [indexedForest,shareLeafForest]
  | succ k ih =>
    rw [indexedForest,shareLeafForest,ih]
    exact ⟨fun h => h.elim (fun h => ⟨0,h⟩) (fun ⟨i,hi⟩ => ⟨i.succ,hi⟩),
      fun ⟨i,hi⟩ => Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j,h⟩) i hi⟩

theorem plug_ordered (S : Spine X) (V : CompactTree X) (ho : (S.plug V).orderedForks) :
    V.orderedForks := by
  induction S with
  | hole => exact ho
  | fork q L S R ih =>
    exact ih ((orderedForest_append_iff q L (.cons (S.plug V) R)).mp ho).2.2.1

theorem child_ordered (ho : (S.plug (.fork p (indexedForest T))).orderedForks) (r : Fin k) :
    (T r).orderedForks :=
  (CompactForest.ordered_indexed_child p T (plug_ordered S _ ho) r).2.1

structure Internal (T : Fin k → CompactTree X) (x y : X) (r : Fin k) : Prop where
  first : x ∈ (T r).labels
  second : y ∈ (T r).labels
  distinct : x ≠ y
  split : ¬(T r).shareLeaf x y

theorem Internal.level (h : Internal T x y r)
    (hn : (S.plug (.fork p (indexedForest T))).labels.Nodup) :
    let V := S.plug (.fork p (indexedForest T))
    V.sharedLevel x y = (T r).sharedLevel x y ∧ ¬ V.shareLeaf x y := by
  have hd := forest_nodup hn
  have hx : x ∈ (CompactTree.fork p (indexedForest T)).labels := (mem_indexedForest_labels T x).mpr ⟨r,h.first⟩
  have hy : y ∈ (CompactTree.fork p (indexedForest T)).labels := (mem_indexedForest_labels T y).mpr ⟨r,h.second⟩
  constructor
  · rw [S.level_in_plug _ hn hx hy]
    exact sharedLevel_indexedFork_of_same p x y T r ⟨h.first,h.second⟩
      (fun j hj e => hj (unique_child_index T hd e.1 h.first))
  rw [S.shareLeaf_plug _ _ _ (S.omitsOutside_of_plug_nodup _ hn hy),shareLeaf,indexed_share]
  rintro ⟨j,hj⟩
  have he := unique_child_index T hd (shareLeaf_mem_labels x y _ hj).1 h.first
  exact h.split (he ▸ hj)

theorem Internal.child (h : Internal T x y r) (hn : (forestLabels (indexedForest T)).Nodup) :
    pairChild T x y = some r := by
  rw [pairChild,(activeChild_some T hn x r).mpr h.first]

end
end SKSharp.Heat.Cubic
