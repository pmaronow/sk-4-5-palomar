module
public import SpineReorder

@[expose] public section

open MeasureTheory Set Filter Multiset
open scoped Classical
namespace SKSharp.Heat
noncomputable section

variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {S : Spine X}

open CompactTree
local infixr:65 " +++ " => CompactForest.append
variable {V : CompactTree X} {l r A B P : CompactForest X} {f : CompactTree X → ℝ}

namespace Rearranged

lemma append_share (x y : X) (l r : CompactForest X) :
    shareLeafForest x y (l +++ r) ↔ shareLeafForest x y l ∨ shareLeafForest x y r := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append,shareLeafForest]
  | cons t ts _ ih => simp only [CompactForest.append,shareLeafForest,ih,or_assoc]

theorem share (e : Rearranged T U) (x y : X) :
    T.shareLeaf x y ↔ U.shareLeaf x y := by
  induction e with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | inside p l r _ ih =>
    simp only [shareLeaf,append_share,shareLeafForest,ih]
  | swap => simp only [shareLeaf,append_share]; tauto
  | flat => simp only [shareLeaf,append_share,shareLeafForest]

lemma append_level (x y : X) (p : ClockLevel) (l r : CompactForest X) :
    sharedLevelForest x y p (l +++ r) =
      sharedLevelForest x y (sharedLevelForest x y p r) l := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons t ts _ ih => simp only [CompactForest.append,sharedLevelForest,ih]

lemma skip (p : ClockLevel) {l : CompactForest X}
    (h : ¬(x ∈ forestLabels l ∧ y ∈ forestLabels l)) : sharedLevelForest x y p l = p := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons t ts _ ih =>
    simp only [forestLabels,Multiset.mem_add] at h
    rw [sharedLevelForest,ite_eq_right (by tauto)]
    exact ih (by tauto)

lemma exchange (x y : X) (p : ClockLevel) (hd : Disjoint (forestLabels A) (forestLabels B)) :
    sharedLevelForest x y (sharedLevelForest x y p B) A =
      sharedLevelForest x y (sharedLevelForest x y p A) B := by
  by_cases h : x ∈ forestLabels A
  · have hb : ¬(x ∈ forestLabels B ∧ y ∈ forestLabels B) :=
      fun e => Multiset.disjoint_left.mp hd h e.1
    rw [skip _ hb,skip _ hb]
  · have ha : ¬(x ∈ forestLabels A ∧ y ∈ forestLabels A) := fun e => h e.1
    rw [skip _ ha,skip _ ha]

lemma level_flat (x y : X) (p : ClockLevel) (hd : Disjoint (forestLabels B) (forestLabels R)) :
    sharedLevelForest x y p (.cons (.fork p B) R) = sharedLevelForest x y p (B +++ R) := by
  rw [sharedLevelForest,CompactTree.labels,sharedLevel,append_level]
  split
  · next h =>
    have hr : ¬(x ∈ forestLabels R ∧ y ∈ forestLabels R) :=
      fun e => Multiset.disjoint_left.mp hd h.1 e.1
    rw [skip _ hr]
  · next h => rw [skip _ h]

theorem level (e : Rearranged T U) (x y : X) (h : T.labels.Nodup) :
    T.sharedLevel x y = U.sharedLevel x y := by
  induction e with
  | refl => rfl
  | symm e ih => exact (ih (e.labels.symm ▸ h)).symm
  | trans e _ ih ih' => exact (ih h).trans (ih' (e.labels ▸ h))
  | inside p l r e ih =>
    simp only [CompactTree.labels,Spine.append_labels,forestLabels,Multiset.nodup_add] at h
    simp only [sharedLevel,append_level,sharedLevelForest,ih h.2.1.1,e.labels]
  | swap p l A B r =>
    simp only [CompactTree.labels,Spine.append_labels,Multiset.nodup_add] at h
    have hd : Disjoint (forestLabels A) (forestLabels B) :=
      Multiset.disjoint_left.mpr fun ha hb =>
        Multiset.disjoint_left.mp h.2.1.2.2 ha (Multiset.mem_add.mpr (.inl hb))
    simp only [sharedLevel,append_level]
    rw [exchange x y _ hd]
  | flat p l b r =>
    simp only [CompactTree.labels,Spine.append_labels,forestLabels,Multiset.nodup_add] at h
    rw [sharedLevel,sharedLevel,append_level,append_level x y p l,level_flat x y p h.2.1.2.2]

end Rearranged

end
end SKSharp.Heat
