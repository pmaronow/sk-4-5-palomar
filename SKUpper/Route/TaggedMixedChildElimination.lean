module
public import SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedMixedChildRank
import Mathlib.Tactic.Ring

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

namespace SKUpper.Route

def taggedDistinctChildSum {ι : Type} [DecidableEq ι] (C : Finset ι) (f : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ C, ∑ j ∈ C.erase i, f i j

private theorem distinctChildSum_swap {ι : Type} [DecidableEq ι]
    (C : Finset ι) (f : ι → ι → ℝ) :
    taggedDistinctChildSum C (fun i j => f j i) = taggedDistinctChildSum C f := by
  have hErase (i : ι) : C.erase i = C.filter (fun j => j ≠ i) := by
    ext j
    simp [and_comm]
  unfold taggedDistinctChildSum
  simp_rw [hErase _, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

private theorem distinctChildSum_left {ι : Type} [DecidableEq ι]
    (C : Finset ι) (f : ι → ℝ) :
    taggedDistinctChildSum C (fun i _ => f i) =
      ((C.card : ℝ) - 1) * ∑ i ∈ C, f i := by
  unfold taggedDistinctChildSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hc : (C.erase i).card + 1 = C.card := by
    rw [Finset.card_erase_of_mem hi]
    have hp := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have hc' : ((C.erase i).card : ℝ) = (C.card : ℝ) - 1 := by
    apply eq_sub_iff_add_eq.mpr
    exact_mod_cast hc
  simp [Finset.sum_const, nsmul_eq_mul, hc']

private theorem distinctChildSum_centered {ι : Type} [DecidableEq ι]
    (C : Finset ι) (F : ι → ι → ℝ) (G : ι → ℝ) (H c : ℝ) :
    let charge := ((C.card : ℝ) - 1) * c
    taggedDistinctChildSum C F - 2 * charge * (∑ i ∈ C, G i) + (charge ^ 2 + c*charge) * H =
      taggedDistinctChildSum C (fun i j => F i j - c * G i - c * G j + c ^ 2 * H) := by
  let n := (C.card : ℝ)
  have hExpand : taggedDistinctChildSum C (fun i j => F i j - c * G i - c * G j + c ^ 2 * H) =
      taggedDistinctChildSum C F - c * taggedDistinctChildSum C (fun i _ => G i) -
        c * taggedDistinctChildSum C (fun _ j => G j) +
        c ^ 2 * taggedDistinctChildSum C (fun _ _ => H) := by
    unfold taggedDistinctChildSum
    simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  dsimp only
  rw [hExpand, distinctChildSum_swap C (fun i _ => G i),
    distinctChildSum_left C G, distinctChildSum_left C (fun _ => H)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

theorem taggedCurrentChildren_centered {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (q : Fin (v+1)) (hs : T.level q < 1) (hAtom : (freeMeasure D) {T.level q} = 0)
    (F : Fin (v+1) → Fin (v+1) → ℝ) (G : Fin (v+1) → ℝ) (H : ℝ) :
    let C := taggedVertexChildren T q
    let c := cdf D (T.level q)
    let a := vertexCharge D T q
    taggedDistinctChildSum C F - 2 * a * (∑ i ∈ C, G i) + (a ^ 2 + c*a) * H =
      taggedDistinctChildSum C (fun i j => F i j - c * G i - c * G j + c ^ 2 * H) := by
  let C := taggedVertexChildren T q
  let c := cdf D (T.level q)
  have hTerminal : Finset.univ.filter (fun i : Fin k => T.terminal i = q) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hi
    exact hs.ne (hi ▸ T.ends i)
  have hDegree : outgoingCount T q = C.card := by
    simp [outgoingCount, hTerminal, C, taggedVertexChildren]
  have hCharge : vertexCharge D T q = ((C.card : ℝ) - 1) * c := by
    rw [vertexCharge, hDegree]
    simp [Measure.real, hAtom, c]
  dsimp only
  rw [hCharge]
  exact distinctChildSum_centered C F G H c

theorem taggedCurrentChildren_cancel_with_atMostOneOccupied {v k : ℕ}
    (D : Trial) (T : MarkedSkeleton v k)
    (q : Fin (v+1)) (hs : T.level q < 1) (hAtom : (freeMeasure D) {T.level q} = 0)
    (F : Fin (v+1) → Fin (v+1) → ℝ) (G : Fin (v+1) → ℝ) (H : ℝ)
    (occupied : Fin (v+1))
    (hEmpty : ∀ i ∈ taggedVertexChildren T q, i ≠ occupied →
      G i = cdf D (T.level q) * H ∧
      ∀ j ∈ taggedVertexChildren T q, i ≠ j →
        F i j = cdf D (T.level q) * G j ∧ F j i = cdf D (T.level q) * G j) :
    let C := taggedVertexChildren T q
    let c := cdf D (T.level q)
    let a := vertexCharge D T q
    taggedDistinctChildSum C F - 2 * a * (∑ i ∈ C, G i) + (a ^ 2 + c*a) * H = 0 := by
  dsimp only
  rw [taggedCurrentChildren_centered D T q hs hAtom F G H]
  unfold taggedDistinctChildSum
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_of_mem_erase hj
  have hij := (Finset.mem_erase.mp hj).1
  dsimp only
  by_cases h : i = occupied
  · have hn : j ≠ occupied := fun e => hij (e.trans h.symm)
    obtain ⟨hG,hF⟩ := hEmpty j hj' hn
    rw [hG,(hF i hi hij).2]
    ring
  · obtain ⟨hG,hF⟩ := hEmpty i hi h
    rw [hG,(hF j hj' (Ne.symm hij)).1]
    ring

end SKUpper.Route
