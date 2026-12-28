module
public import SKUpper.Route.TaggedMixedChildPlacement
public import SKUpper.Route.TaggedMixedChildElimination
import all SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.Route.TaggedMixedChildElimination
import Mathlib.Tactic.Ring

public section
noncomputable section
open FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

namespace SKUpper.Route

private theorem taggedCutPartSet_sum {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (f : Option (Fin (v+1)) → ℝ) :
    (∑ p ∈ taggedCutPartSet T q, f p) =
      f none + ∑ i ∈ taggedVertexChildren T q, f (some i) := by
  unfold taggedCutPartSet
  rw [Finset.sum_insert (by simp), Finset.sum_map]
  rfl

theorem taggedCutPairs_sum {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (F : Option (Fin (v+1)) × Option (Fin (v+1)) → ℝ) :
    (∑ p ∈ taggedCutPairs T q, F p) =
      F (none,none) +
        (∑ i ∈ taggedVertexChildren T q, (F (some i,none) + F (none,some i))) +
        taggedDistinctChildSum (taggedVertexChildren T q) (fun i j => F (some i,some j)) := by
  let C := taggedVertexChildren T q
  have hInner (i : Fin (v+1)) :
      (∑ j ∈ C, if i ≠ j then F (some i,some j) else 0) =
        ∑ j ∈ C.erase i, F (some i,some j) := by
    have hErase : C.erase i = C.filter (fun j => i ≠ j) := by
      ext j
      simp [ne_comm,and_comm]
    rw [hErase,Finset.sum_filter]
  unfold taggedCutPairs
  rw [Finset.sum_filter]
  change (∑ p ∈ taggedCutPartSet T q ×ˢ taggedCutPartSet T q,
    if p.1 = none ∨ p.1 ≠ p.2 then F p else 0) = _
  rw [Finset.sum_product]
  simp_rw [taggedCutPartSet_sum]
  simp only [Prod.fst,Prod.snd,true_or,ite_true,Option.some_ne_none,ne_eq,Option.some.injEq,false_or]
  change F (none,none) + (∑ i ∈ C, F (none,some i)) +
      (∑ i ∈ C, (F (some i,none) + (∑ j ∈ C, if i ≠ j then F (some i,some j) else 0))) = _
  simp_rw [hInner]
  simp only [taggedDistinctChildSum,Finset.sum_add_distrib]
  ring

end SKUpper.Route
