module
public import SitesOriginal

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

local instance : DecidableEq (Name O) := Classical.decEq _
variable [Fintype O]

def siteError (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (T : CompactTree (Name O)) : ℝ := original Q μ (errorTest Q F G) T

omit [Fintype O] in
theorem siteError_nonneg (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (T : CompactTree (Name O)) : 0 ≤ siteError Q μ F G T :=
  original_nonneg Q μ _ (error_nonneg Q F G) T

def siteAllowance (ν : Measure ClockLevel) (k z : ℕ) (E : ℝ) :=
  compactRunEnvelope (1+(‖Q.floor‖+ν.real univ)+ν.real univ)
    (2^(k+1)^2*(markedLoss Q k * E)) (2*k) z

theorem coefficient_error [Nonempty O]
    (hμ : μ ∈ scalarFloor Q.floor) (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0)
    (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w| ≤ 1)
    (T : CompactTree (Name O)) (ht : T.labels = (emptyNames O).val) (ho : T.orderedForks)
    (A : Labels) :
    let ν := parisiFreeMeasure μ Q.floor
    let w := CompactWeights.ofFree Q.floor ν
    |Q.coefficient μ w F L T A - restoredCoefficient Q μ w G L T A| ≤
      siteAllowance Q ν A.card T.size (siteError Q μ F G T) := by
  intro ν w
  have hm := scalar_admissible Q μ L hL A
  have hf := hm.mul (rest_admissible Q μ F L hL A)
  have hg := hm.mul (restored_admissible Q μ G A)
  let E := siteError Q μ F G T
  have hE : 0 ≤ E := siteError_nonneg Q μ F G T
  have hp := mul_nonneg (markedLoss_nonneg Q A.card) hE
  have hC : 0 ≤ cumulantBound A * (markedLoss Q A.card * E) :=
    mul_nonneg (by unfold cumulantBound; positivity) hp
  have ha : ∀ x ∈ tags marks A, ¬ (fun x => x ∈ emptyNames O) x := avoids_old A
  unfold siteAllowance
  rw [← tags_len (pair := marks (O := O)) (fun _ => rfl) A]
  apply hf.run_diff_le hg hC ha Q.floor ν 0 T ho
  intro U hu he hl
  rw [ht,tags_labels] at hl
  have e := physical_error Q μ F G L A U
  rw [original_marginal Q μ hμ hν _ ht ho hu he hl] at e
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (abs_scalarFactor Q μ L hL A U) e (abs_nonneg _)
    (by unfold cumulantBound; positivity)

end
end SKSharp.Heat.Sites
