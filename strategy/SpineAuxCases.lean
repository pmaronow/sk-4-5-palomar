module
public import SpineOneAux
public import SpineDepart
public import EnergyForestPairReceipt
public import KRetainedTieSupport

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree Deletion
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

namespace Spine
open SKSharp.Thermal SKSharp.Energy CompactShape

variable {d b c m k : X} {t : ClockLevel} {K : CompactForest X}

open Multiset
variable {r u v l : X} {U₀ : Option ClockLevel}

structure Auxiliary (k x y : X) (t q : ClockLevel) (R : CompactForest X) : Prop where
  order : orderedForest t R
  labels : forestLabels R = k ::ₘ x ::ₘ y ::ₘ 0
  pair : R.trimKeep (fun u => u ∈ ({x,y} : Finset X)) = delayedPairForest x y q ∨
    (t = q ∧ R.trimKeep (fun u => u ∈ ({x,y} : Finset X)) = two x y)

open Sites

lemma aux_initial (x y : X) (p q : ClockLevel) :
    orderedForest (min p q) (sideForest x y p q) ∧
    forestLabels (sideForest x y p q) = x ::ₘ y ::ₘ 0 ∧
    (sideForest x y p q).size ≤ 3 := by
  unfold sideForest
  split
  next h =>
    simp [two,orderedForest,orderedForks,twig,forestLabels,CompactTree.labels,CompactForest.size,
      CompactTree.size,min_eq_left h.le,h]
  · simp [two,orderedForest,orderedForks,twig,forestLabels,CompactTree.labels,CompactForest.size,
      CompactTree.size]

lemma aux_pair (x y : X) (p q : ClockLevel) :
    let R := (sideForest x y p q).trimKeep (fun u => u ∈ ({x,y} : Finset X))
    R = delayedPairForest x y q ∨ min p q = q ∧ R = two x y := by
  have hx : x ∈ ({x,y} : Finset X) := by simp
  have hy : y ∈ ({x,y} : Finset X) := by simp
  unfold sideForest
  split
  · left
    simp only [delayedPairForest,two,CompactForest.trimKeep,CompactTree.trimKeep,trim_twig hx,trim_twig hy]
  next h =>
    right
    exact ⟨min_eq_right (le_of_not_gt h),by simp only [two,CompactForest.trimKeep,trim_twig hx,trim_twig hy]⟩

lemma aux_fresh (p q : ClockLevel) (h : k ∉ ({x,y} : Finset X)) :
    Auxiliary k x y (min p q) q (.cons (twig k) (sideForest x y p q)) := by
  obtain ⟨ho,hl,_⟩ := aux_initial x y p q
  refine ⟨⟨by simp [twig],trivial,ho⟩,?_,?_⟩
  · simp only [forestLabels,twig,CompactTree.labels,hl,cons_add,zero_add]
  · rw [CompactForest.trimKeep,no_twig h]
    exact aux_pair x y p q

lemma aux_child (p q : ClockLevel)
    (ho : orderedForest (min p q) R)
    (he : R.trimKeep (fun u => u ∈ ({x,y} : Finset X)) =
      (sideForest x y p q).trimKeep (fun u => u ∈ ({x,y} : Finset X)))
    (hl : forestLabels R = k ::ₘ forestLabels (sideForest x y p q)) :
    Auxiliary k x y (min p q) q R := by
  rw [(aux_initial x y p q).2.1] at hl
  exact ⟨ho,hl,by rw [he]; exact aux_pair x y p q⟩

lemma frame_separate (R : CompactForest X) (t : ClockLevel) (T : CompactTree X)
    (hn : ((sideFrame t R).plug T).labels.Nodup)
    (hk : k ∈ forestLabels R) (hm : m ∈ T.labels) :
    ¬((sideFrame t R).plug T).shareLeaf m k := by
  rw [frame_labels,nodup_add] at hn
  rw [(frame_first t R T).share,shareLeaf,shareLeafForest]
  rintro (h|h)
  · exact Multiset.disjoint_left.mp hn.2.2 hk (SKSharp.Scalar.shareLeaf_mem_labels m k T h).2
  · exact Multiset.disjoint_left.mp hn.2.2 (SKSharp.Scalar.shareLeafForest_mem_labels m k R h).1 hm

end Spine

end
end SKSharp.Heat
