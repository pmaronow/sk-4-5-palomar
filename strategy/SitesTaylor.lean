module
public import WeakClock
public import SitesObserve
public import HeatMomentExpansion

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open scoped Nat

def taylor (pool : Labels) (r : ℕ) (f : Labels → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r+1), poolAverage pool j f / (j ! : ℝ)

lemma taylor_diff {pool : Labels} {r : ℕ} (hr : r ≤ pool.card) (f g : Labels → ℝ)
    (E : ℕ → ℝ) (he : ∀ A, |f A - g A| ≤ E A.card) :
    |taylor pool r f - taylor pool r g| ≤ ∑ j ∈ Finset.range (r+1), E j / (j ! : ℝ) := by
  unfold taylor
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun j hj => ?_))
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j !))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hj' : j ≤ pool.card := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hr
  have h := abs_poolAverage_le pool hj' (f := fun A => f A - g A) (r := E j)
    (fun A hA => by simpa only [(Finset.mem_powersetCard.mp hA).2] using he A)
  simpa only [poolAverage,Finset.sum_sub_distrib,mul_sub] using h

def siteBudget (ν : Measure ClockLevel) (r z : ℕ) (E : ℝ) : ℝ :=
  E + ∑ j ∈ Finset.range (r+1), siteAllowance Q ν j z E / (j ! : ℝ)

variable [Fintype O]

theorem restore_row (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hN : D.N=n+1) (hν : ∀ q, freeMeasure D {q}=0) (a b : O)
    (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (hi : Invariant G) (T : CompactTree (Name O)) (ht : T.labels = (emptyNames O).val)
    (ho : T.orderedForks) (pool : Labels) (r : ℕ) (hr : r ≤ pool.card) :
    let Q := ofTrial D hn hρ clock
    let μ := D.profile.val
    let v := CompactWeights.ofFree D.s (freeMeasure D)
    |original Q μ (timesOverlap G a b) T - taylor pool r (restoredCoefficient Q μ v G (pair a b) T)| ≤
      |Q.W μ F (pair a b) true ∅ ∅ T - taylor pool r (Q.coefficient μ v F (pair a b) T)| +
        siteBudget Q (freeMeasure D) r T.size (siteError Q μ F G T) := by
  intro Q μ v
  let _ : Nonempty O := ⟨a⟩
  have h := observe D hn hρ clock hN a b F G hi T ht
  have e := taylor_diff hr (Q.coefficient μ v F (pair a b) T)
    (restoredCoefficient Q μ v G (pair a b) T)
    (fun k => siteAllowance Q (freeMeasure D) k T.size (siteError Q μ F G T))
    (coefficient_error Q μ D.profile.property hν F G _ (fun z => (pair_abs a b z).le) T ht ho)
  unfold siteBudget
  have he := abs_sub_le (original Q μ (timesOverlap G a b) T)
    (Q.W μ F (pair a b) true ∅ ∅ T) (taylor pool r (restoredCoefficient Q μ v G (pair a b) T))
  refine he.trans ?_
  rw [abs_sub_comm (original ..),add_left_comm]
  exact add_le_add h ((abs_sub_le _ _ _).trans (add_le_add le_rfl e))

end
end SKSharp.Heat.Sites
