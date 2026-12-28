module
public import SKUpper.Assemblies.III.RouteSingleForkNativeBoundary
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
open scoped BigOperators Classical ENNReal

namespace SKUpper.Route
open private eVariationOn_add_bound from SKUpper.Assemblies.III.RouteSingleForkScalarProduct

def rankClockCell {n : ℕ} (level : Fin n → Level) (key : Fin n → Ordering) : Set Level :=
  {q | ∀ i, compare q (level i) = key i}

theorem rankClockCell_ordered {n : ℕ} (level : Fin n → Level)
    (key : Fin n → Ordering) : (rankClockCell level key).OrdConnected := by
  constructor
  intro a ha b hb q hq i
  have left := ha i
  have right := hb i
  cases h : key i with
  | lt =>
    rw [h] at right
    exact compare_lt_iff_lt.mpr (hq.2.trans_lt (compare_lt_iff_lt.mp right))
  | eq =>
    rw [h] at right left
    exact compare_eq_iff_eq.mpr (le_antisymm (hq.2.trans_eq (compare_eq_iff_eq.mp right))
      ((compare_eq_iff_eq.mp left).symm.trans_le hq.1))
  | gt =>
    rw [h] at left
    exact compare_gt_iff_gt.mpr ((compare_gt_iff_gt.mp left).trans_le hq.1)

theorem rankClockCell_tie_singleton {n : ℕ} (level : Fin n → Level)
    {key : Fin n → Ordering} {i : Fin n} (hi : key i = .eq) :
    (rankClockCell level key).Subsingleton := by
  intro a ha b hb
  exact (compare_eq_iff_eq.mp ((ha i).trans hi)).trans
    (compare_eq_iff_eq.mp ((hb i).trans hi)).symm

theorem rankClockCell_avoid {n : ℕ} (level : Fin n → Level)
    {key : Fin n → Ordering} (h : ∀ i, key i ≠ .eq) {q : Level}
    (hq : q ∈ rankClockCell level key) (i : Fin n) : q ≠ level i :=
  fun e => h i ((hq i).symm.trans (compare_eq_iff_eq.mpr e))

theorem variation_of_actualRankClockCells {n : ℕ} (level : Fin n → Level)
    {S : Set Level} (ordered : S.OrdConnected) (f : Level → ℝ)
    (supported : S.indicator f = f)
    {A V : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V) (amp : ∀ q ∈ S, |f q| ≤ A)
    (strict : ∀ key : Fin n → Ordering, (∀ i, key i ≠ .eq) →
      eVariationOn f (S ∩ rankClockCell level key) ≤ ENNReal.ofReal V) :
    eVariationOn f univ ≤ (Fintype.card (Fin n → Ordering) : ℝ≥0∞) * ENNReal.ofReal (V + 2 * A) := by
  let piece (key : Fin n → Ordering) := S ∩ rankClockCell level key
  let row (key : Fin n → Ordering) := (piece key).indicator f
  have bounds (key : Fin n → Ordering) :
      eVariationOn (row key) univ ≤ ENNReal.ofReal (V + 2 * A) := by
    have var : eVariationOn f (piece key) ≤ ENNReal.ofReal V := by
      by_cases h : ∀ i, key i ≠ .eq
      · exact strict key h
      · push Not at h
        obtain ⟨i,hi⟩ := h
        have singleton : (piece key).Subsingleton :=
          fun _ ha _ hb => rankClockCell_tie_singleton level hi ha.2 hb.2
        rw [eVariationOn.subsingleton _ singleton]
        positivity
    exact (singleForkOrderedCell_indicator_variation
      (ordered.inter (rankClockCell_ordered level key)) f hA hV
      (fun q hq => amp q hq.1) var).2
  have hsum : (fun q => ∑ key, row key q) = f := by
    funext q
    let k : Fin n → Ordering := fun i => compare q (level i)
    have eq (other : Fin n → Ordering) (ne : other ≠ k) : row other q = 0 := by
      have off : q ∉ piece other := fun h => ne (funext fun i => (h.2 i).symm)
      exact indicator_of_notMem off _
    rw [Finset.sum_eq_single k (fun other _ ne => eq other ne) (by simp)]
    have mem : q ∈ rankClockCell level k := fun _ => rfl
    change (piece k).indicator f q = f q
    by_cases h : q ∈ S
    · exact indicator_of_mem (s := piece k) ⟨h,mem⟩ _
    · rw [indicator_of_notMem (fun hm : q ∈ piece k => h hm.1)]
      have ex := congrFun supported q
      simpa only [indicator_of_notMem h] using ex
  have hFinite (F : Finset (Fin n → Ordering)) :
      eVariationOn (fun q => ∑ key ∈ F, row key q) univ ≤
        ∑ _key ∈ F, ENNReal.ofReal (V + 2 * A) := by
    induction F using Finset.induction_on with
    | empty => simp [eVariationOn]
    | insert k F notMem ih =>
      simp_rw [Finset.sum_insert notMem]
      exact (eVariationOn_add_bound univ _ _).trans (add_le_add (bounds k) ih)
  rw [← hsum]
  exact (hFinite Finset.univ).trans_eq (by simp [nsmul_eq_mul])

end SKUpper.Route
