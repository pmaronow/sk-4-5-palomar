module
public import SKUpper.Route.Marked.SingleFirstSeparateLayout
public import SKUpper.Route.TaggedSingleChildFirstRankReads
public import SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedTiedFourFirstRankJet
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativeFollowup
open scoped BigOperators Classical

namespace SKUpper.Route
open TaggedLaterV3
open private orderedSquare_eq_pair from SKUpper.Route.TaggedTiedFourFirstRankJet
set_option backward.isDefEq.respectTransparency false

theorem singleStrictFirstPair_childJet {D : Trial} (clock : VarianceClockGeometry D)
    (p t : Level) (h : p ≤ t) (x : ℝ) :
    childJetAt (tiedFourPairContinuation D (varianceMap D p) (varianceMap D t)) x =
      (singleForkFirstPairRead D p t x,singleForkFirstPairSlope D p t x) :=
  Prod.ext (orderedSquare_eq_pair D _ _ (clock.2.2.2.2.1.monotone h) x).symm
    (singleForkFirstPairSlope_eq clock p t h x).symm

section
variable {ι : Type} [DecidableEq ι]

private def childSingleSum (S : Finset ι) (e d : ι → ℝ) : ℝ :=
  ∑ j ∈ S, d j * ∏ i ∈ S.erase j, e i

private theorem childSingleSum_insert {a : ι} {S : Finset ι} (ha : a ∉ S) (e d : ι → ℝ) :
    childSingleSum (insert a S) e d =
      d a * (∏ i ∈ S,e i) + e a * childSingleSum S e d := by
  unfold childSingleSum
  rw [Finset.sum_insert ha,Finset.erase_insert ha,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have ne : a ≠ i := fun eq => ha (eq.symm ▸ hi)
  rw [Finset.erase_insert_of_ne ne,Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
  ring

private theorem pair_as_single (S : Finset ι) (e d : ι → ℝ) :
    taggedChildPairSum S e d d = ∑ i ∈ S, d i * childSingleSum (S.erase i) e d := by
  unfold taggedChildPairSum childSingleSum
  simp only [Finset.mul_sum,mul_assoc]

private theorem pair_insert {a : ι} {S : Finset ι} (ha : a ∉ S) (e d : ι → ℝ) :
    taggedChildPairSum (insert a S) e d d =
      2 * d a * childSingleSum S e d + e a * taggedChildPairSum S e d d := by
  rw [pair_as_single,Finset.sum_insert ha,Finset.erase_insert ha]
  have split : (∑ i ∈ S, d i * childSingleSum ((insert a S).erase i) e d) =
      ∑ i ∈ S, (d a * (d i * ∏ j ∈ S.erase i, e j) + e a * (d i * childSingleSum (S.erase i) e d)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have ne : a ≠ i := fun eq => ha (eq.symm ▸ hi)
    rw [Finset.erase_insert_of_ne ne,childSingleSum_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring
  rw [split,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← pair_as_single]
  change d a * childSingleSum S e d + (d a * childSingleSum S e d + _) = _
  ring

private theorem list_childCoefficients (L : List ι) (uniq : L.Nodup) (e d : ι → ℝ) :
    childProductCoefficients (L.map fun i => (e i,d i)) =
      (∏ i ∈ L.toFinset,e i, childSingleSum L.toFinset e d, taggedChildPairSum L.toFinset e d d) := by
  induction L with
  | nil => simp [childProductCoefficients,childSingleSum,taggedChildPairSum]
  | cons a L ih =>
    have ha : a ∉ L.toFinset := by simpa using (List.nodup_cons.mp uniq).1
    simp only [List.map_cons,List.toFinset_cons,childProductCoefficients,ih (List.nodup_cons.mp uniq).2,
      Finset.prod_insert ha,childSingleSum_insert ha,pair_insert ha]

theorem taggedChildPairSum_eq_roster (S : Finset ι) (L : List ι) (uniq : L.Nodup)
    (sub : ∀ i ∈ L, i ∈ S) (e d : ι → ℝ)
    (unused : ∀ i ∈ S, i ∉ L → e i = 1 ∧ d i = 0) :
    taggedChildPairSum S e d d = childPairCoefficient (L.map fun i => (e i,d i)) := by
  have subset : L.toFinset ⊆ S := fun _ hi => sub _ (List.mem_toFinset.mp hi)
  have more : ∀ a ∈ S \ L.toFinset, e a = 1 ∧ d a = 0 := by
    intro a ha
    exact unused a (Finset.mem_sdiff.mp ha).1 (fun h => (Finset.mem_sdiff.mp ha).2 (List.mem_toFinset.mpr h))
  let E := S \ L.toFinset
  have strip (F : Finset ι) (outside : ∀ a ∈ F, a ∉ L.toFinset ∧ e a = 1 ∧ d a = 0) :
      taggedChildPairSum (F ∪ L.toFinset) e d d = taggedChildPairSum L.toFinset e d d := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih =>
      obtain ⟨no,one,zero⟩ := outside a (Finset.mem_insert_self _ _)
      have tail := ih (fun i hi => outside i (Finset.mem_insert_of_mem hi))
      rw [Finset.insert_union,pair_insert (Finset.notMem_union.mpr ⟨ha,no⟩),zero,one,tail]
      ring
  have all : E ∪ L.toFinset = S := Finset.sdiff_union_of_subset subset
  rw [← all,strip]
  · exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (list_childCoefficients L uniq e d)).symm
  · intro a ha
    exact ⟨(Finset.mem_sdiff.mp ha).2,more a ha⟩

end
end SKUpper.Route
