module
public import SKUpper.MarkedAdapters.FiniteRootRankMassV4
public import SKUpper.MarkedAdapters.FiniteRootAffineSchedule
import QuantitativeFollowup.ConcentratingSegment

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper
open scoped Classical BigOperators
namespace SKUpper.Marked

theorem finiteProfile_freeRankSplitSumV4 {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1) (n : ℕ) (hn : q n = 0)
    (hMass : ∀ j < n, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (F : Level → ℝ) (hF : Integrable F (QuantitativeFollowup.parisiFreeMeasure R.μ R.s)) :
    let a := finiteRootScheduleMass R q n
    (∫ r, F r ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
      (1-a 0)*F (q 0) + ∑ j ∈ Finset.range n, (a j - a (j+1)) * F (q (j+1)) := by
  intro a
  rw [finiteProfile_freeRankAtomSumV4 R hr q hq h0 n hn hMass F hF]
  cases n with
  | zero => exact False.elim (one_ne_zero (h0.symm.trans hn))
  | succ t =>
    have ha (j : ℕ) (hj : j < t+1) : a j = Paper.parisiCDF R.μ (q (j+1)) := ite_eq_left hj
    have hEnd : a (t+1) = R.s := ite_eq_right (lt_irrefl _)
    have hTop : Paper.parisiCDF R.μ (q 0) = 1 := by
      rw [h0]
      exact QuantitativeFollowup.parisiCDF_one_of_one_le _ _ le_rfl
    rw [Finset.sum_range_succ' (f := fun j => (Paper.parisiCDF R.μ (q j) -
      Paper.parisiCDF R.μ (q (j+1))) * F (q j)), Finset.sum_range_succ (f := fun j => (a j-a (j+1))*F (q (j+1))),
      hEnd,ha t (Nat.lt_succ_self _),hn,ha 0 (Nat.zero_lt_succ _),hTop]
    have eq : (∑ j ∈ Finset.range t, (a j-a (j+1))*F (q (j+1))) =
      ∑ j ∈ Finset.range t, (Paper.parisiCDF R.μ (q (j+1)) - Paper.parisiCDF R.μ (q (j+1+1)))*F (q (j+1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have ht := Finset.mem_range.mp hj
      rw [ha j (by omega), ha (j+1) (by omega)]
    rw [eq,show ((0 : Level) : ℝ) = 0 from rfl]
    ring

end SKUpper.Marked
