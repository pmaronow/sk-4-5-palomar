module
public import HeatEndpointTests
public import HeatGridTreeLaw

@[expose] public section

open Multiset Filter
open scoped Classical Topology

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X : Type}

mutual
  def shapeLabels : CompactShape X → Multiset X
    | .leaf A => A
    | .fork ts => forestShapeLabels ts
  def forestShapeLabels : CompactForestShape X → Multiset X
    | .nil => 0
    | .cons t ts => shapeLabels t + forestShapeLabels ts
end

mutual
  theorem labels_realize : (t : CompactShape X) → (q : clocks t) → (realize t q).labels = shapeLabels t
    | .leaf _, _ => rfl
    | .fork ts, q => labels_realizeForest ts q.2
  theorem labels_realizeForest :
      (ts : CompactForestShape X) → (q : forestClocks ts) → CompactTree.forestLabels (realizeForest ts q) = forestShapeLabels ts
    | .nil, _ => rfl
    | .cons t ts, q => congrArg₂ (· + ·) (labels_realize t q.1) (labels_realizeForest ts q.2)
end

mutual
  def coincide (x y : X) : CompactShape X → Prop
    | .leaf A => x ∈ A ∧ y ∈ A
    | .fork ts => coincideForest x y ts
  def coincideForest (x y : X) : CompactForestShape X → Prop
    | .nil => False
    | .cons t ts => coincide x y t ∨ coincideForest x y ts
end

mutual
  theorem shareLeaf_realize (x y : X) : (t : CompactShape X) → (q : clocks t) →
      CompactTree.shareLeaf x y (realize t q) ↔ coincide x y t
    | .leaf _, _ => Iff.rfl
    | .fork ts, q => shareLeaf_realizeForest x y ts q.2
  theorem shareLeaf_realizeForest (x y : X) : (ts : CompactForestShape X) → (q : forestClocks ts) →
      CompactTree.shareLeafForest x y (realizeForest ts q) ↔ coincideForest x y ts
    | .nil, _ => Iff.rfl
    | .cons t ts, q => or_congr (shareLeaf_realize x y t q.1) (shareLeaf_realizeForest x y ts q.2)
end

mutual
  theorem continuous_sharedLevel (x y : X) : (t : CompactShape X) →
      Continuous (fun q : clocks t => CompactTree.sharedLevel x y (realize t q))
    | .leaf _ => continuous_const
    | .fork ts => continuous_sharedLevelForest x y ts
  theorem continuous_sharedLevelForest (x y : X) : (ts : CompactForestShape X) →
      Continuous (fun q : ClockLevel × forestClocks ts => CompactTree.sharedLevelForest x y q.1 (realizeForest ts q.2))
    | .nil => continuous_fst
    | .cons t ts => by
      by_cases h : x ∈ shapeLabels t ∧ y ∈ shapeLabels t
      · have he (q : ClockLevel × forestClocks (.cons t ts)) :
          CompactTree.sharedLevelForest x y q.1 (realizeForest (.cons t ts) q.2) =
            CompactTree.sharedLevel x y (realize t q.2.1) := by
          simp [realizeForest,CompactTree.sharedLevelForest,labels_realize,h]
        simp_rw [he]
        exact (continuous_sharedLevel x y t).comp (continuous_fst.comp continuous_snd)
      · have he (q : ClockLevel × forestClocks (.cons t ts)) :
          CompactTree.sharedLevelForest x y q.1 (realizeForest (.cons t ts) q.2) =
            CompactTree.sharedLevelForest x y q.1 (realizeForest ts q.2.2) := by
          simp [realizeForest,CompactTree.sharedLevelForest,labels_realize,h]
        simp_rw [he]
        exact (continuous_sharedLevelForest x y ts).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
end

end
end SKSharp.Heat.CompactShape
