module
public import ShortThermalNamedLaw
public import ShortThermalExactIncidence

@[expose] public section

open MeasureTheory Multiset Set SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X Y : Type}

mutual
  def CompactTree.rename (e : X → Y) : CompactTree X → CompactTree Y
    | .leaf A => .leaf (A.map e)
    | .fork q ts => .fork q (ts.rename e)
  def CompactForest.rename (e : X → Y) : CompactForest X → CompactForest Y
    | .nil => .nil
    | .cons t ts => .cons (t.rename e) (ts.rename e)
end

theorem CompactTree.rename_twig (e : X → Y) (x : X) :
    (CompactTree.twig x).rename e = CompactTree.twig (e x) := rfl

theorem CompactTree.rename_branchAt (e : X → Y) (q : ClockLevel) (x : X) (T : CompactTree X) :
    (CompactTree.branchAt q x T).rename e = CompactTree.branchAt q (e x) (T.rename e) := rfl

theorem CompactForest.rename_length (e : X → Y) (ts : CompactForest X) :
    (ts.rename e).length = ts.length := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    simp only [CompactForest.rename,CompactForest.length,CompactForest.rename_length e ts]
termination_by structural ts

mutual
  theorem CompactTree.choose_rename (e : X → Y) (w : CompactWeights) (x : X) (p : ClockLevel)
      (T : CompactTree X) (f : CompactTree Y → ℝ) :
      CompactTree.choose w (e x) p (T.rename e) f =
        CompactTree.choose w x p T (fun S => f (S.rename e)) := by
    cases T with
    | leaf A =>
      simp only [CompactTree.rename,CompactTree.choose,CompactTree.rename_branchAt,Multiset.map_cons]
    | fork q ts =>
      simp only [CompactTree.rename,CompactTree.choose,CompactForest.rename_length,
        CompactForest.chooseChildren_rename, CompactForest.rename,CompactTree.rename_twig,CompactTree.rename_branchAt]
  theorem CompactForest.chooseChildren_rename (e : X → Y) (w : CompactWeights) (x : X) (p : ClockLevel)
      (ts : CompactForest X) (f : CompactForest Y → ℝ) :
      CompactTree.chooseChildren w (e x) p (ts.rename e) f =
        CompactTree.chooseChildren w x p ts (fun S => f (S.rename e)) := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.rename,CompactTree.chooseChildren,CompactTree.choose_rename,
        CompactForest.chooseChildren_rename]
end

theorem CompactTree.run_rename (e : X → Y) (w : CompactWeights) (p : ClockLevel)
    (L : List X) (T : CompactTree X) (f : CompactTree Y → ℝ) :
    CompactTree.run w p (L.map e) (T.rename e) f =
      CompactTree.run w p L T (fun S => f (S.rename e)) := by
  induction L generalizing T with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons,CompactTree.run,CompactTree.choose_rename,ih]

mutual
  theorem CompactShape.realize_rename (e : X → Y) (t : CompactShape X) (q : clocks t) :
      realize (rename e t) (renameClocks e t q) = (realize t q).rename e := by
    cases t with
    | leaf _ => rfl
    | fork ts =>
      change CompactTree.fork q.1 (realizeForest (renameForest e ts) (renameForestClocks e ts q.2)) = _
      rw [CompactShape.realizeForest_rename]
      rfl
  theorem CompactShape.realizeForest_rename (e : X → Y) (ts : CompactForestShape X) (q : forestClocks ts) :
      realizeForest (renameForest e ts) (renameForestClocks e ts q) = (realizeForest ts q).rename e := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      change CompactForest.cons (realize _ (renameClocks e t q.1))
          (realizeForest _ (renameForestClocks e ts q.2)) = _
      rw [CompactShape.realize_rename,CompactShape.realizeForest_rename]
      rfl
end

mutual
  theorem CompactTree.rename_labels (e : X → Y) (T : CompactTree X) :
      (T.rename e).labels = T.labels.map e := by
    cases T with
    | leaf _ => rfl
    | fork q ts => exact CompactForest.rename_labels e ts
  theorem CompactForest.rename_labels (e : X → Y) (ts : CompactForest X) :
      CompactTree.forestLabels (ts.rename e) = (CompactTree.forestLabels ts).map e := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.rename,CompactTree.forestLabels,Multiset.map_add,
        CompactTree.rename_labels,CompactForest.rename_labels]
end

theorem CompactTree.rename_mem (e : X → Y) (he : Function.Injective e) (T : CompactTree X) (x : X) :
    e x ∈ (T.rename e).labels ↔ x ∈ T.labels := by
  rw [CompactTree.rename_labels, Multiset.mem_map]
  exact ⟨fun ⟨z,hz,hzx⟩ => he hzx ▸ hz,fun hx => ⟨x,hx,rfl⟩⟩

mutual
  theorem CompactTree.shareLeaf_rename (e : X → Y) (he : Function.Injective e) (T : CompactTree X)
      (x y : X) : (T.rename e).shareLeaf (e x) (e y) ↔ T.shareLeaf x y := by
    cases T with
    | leaf A =>
      change e x ∈ A.map e ∧ e y ∈ A.map e ↔ x ∈ A ∧ y ∈ A
      exact and_congr (CompactTree.rename_mem e he (.leaf A) x) (CompactTree.rename_mem e he (.leaf A) y)
    | fork q ts => exact CompactForest.shareLeaf_rename e he ts x y
  theorem CompactForest.shareLeaf_rename (e : X → Y) (he : Function.Injective e) (ts : CompactForest X)
      (x y : X) : CompactTree.shareLeafForest (e x) (e y) (ts.rename e) ↔ CompactTree.shareLeafForest x y ts := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.rename,CompactTree.shareLeafForest,CompactTree.shareLeaf_rename e he,
        CompactForest.shareLeaf_rename e he]
end

mutual
  theorem CompactTree.sharedLevel_rename (e : X → Y) (he : Function.Injective e) (T : CompactTree X)
      (x y : X) : (T.rename e).sharedLevel (e x) (e y) = T.sharedLevel x y := by
    cases T with
    | leaf A => rfl
    | fork q ts => exact CompactForest.sharedLevel_rename e he ts q x y
  theorem CompactForest.sharedLevel_rename (e : X → Y) (he : Function.Injective e) (ts : CompactForest X)
      (q : ClockLevel) (x y : X) :
      CompactTree.sharedLevelForest (e x) (e y) q (ts.rename e) =
        CompactTree.sharedLevelForest x y q ts := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.rename,CompactTree.sharedLevelForest,CompactTree.rename_mem e he,
        CompactTree.sharedLevel_rename e he,CompactForest.sharedLevel_rename e he]
end

end
end SKSharp.Heat
