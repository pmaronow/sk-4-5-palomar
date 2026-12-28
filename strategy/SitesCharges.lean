module
public import SitesLinear
public import HeatTrialPairPrices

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

theorem product_diff {R d : ℝ} (hR : 1 ≤ R) (hd : 0 ≤ d) (A : Finset X) {u v : X → ℝ}
    (hu : ∀ i ∈ A, |u i| ≤ R) (hv : ∀ i ∈ A, |v i| ≤ R)
    (he : ∀ i ∈ A, |u i - v i| ≤ d) :
    |(∏ i ∈ A, u i) - ∏ i ∈ A, v i| ≤ (A.card:ℝ) * d * R^A.card := by
  have hR₀ := zero_le_one.trans hR
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hstep := ih (fun j hj => hu _ (Finset.mem_insert_of_mem hj))
      (fun j hj => hv _ (Finset.mem_insert_of_mem hj))
      (fun j hj => he _ (Finset.mem_insert_of_mem hj))
    have hprod : |∏ j ∈ A, v j| ≤ R^A.card := by
      rw [Finset.abs_prod,← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun j hj => hv _ (Finset.mem_insert_of_mem hj))
    have hi' : i ∈ insert i A := Finset.mem_insert_self ..
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_succ, pow_succ]
    calc
      _ = |u i * ((∏ j ∈ A, u j) - ∏ j ∈ A, v j) + (u i-v i)*(∏ j ∈ A, v j)| := by ring_nf
      _ ≤ R * ((A.card:ℝ) * d * R^A.card) + d * R^A.card := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul (hu i hi') hstep (abs_nonneg _) hR₀)
          (mul_le_mul (he i hi') hprod (abs_nonneg _) hd)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hR (show 0 ≤ d*R^A.card by positivity)]

abbrev restoreRate := 1 + 2*Q.scalarRate

lemma restoreRate_ge : 1 ≤ restoreRate Q := by
  unfold restoreRate
  linarith [Q.scalarRate_pos]

lemma charge_error (i : ℕ) (T : CompactTree (Name O)) (z : Name O → Configuration (n+1)) :
    |compactRestPair Q.alpha Q.center i T (SKRow.restConfiguration ∘ z) -
      compactRestPair Q.alpha Q.center i T z| ≤ Q.alpha/(n+1:ℝ) := by
  have hα := Q.alpha_pos
  unfold compactRestPair
  split
  · rw [sub_self,abs_zero]; positivity
  simp only [Function.comp_apply,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos (half_pos hα)]
  refine (mul_le_mul_of_nonneg_left (SKRow.restOverlap_error Q.n_pos _ _) (half_pos hα).le).trans ?_
  exact le_of_eq (by ring)

lemma abs_restored (i : ℕ) (T : CompactTree (Name O)) (z : Name O → Configuration (n+1)) :
    |compactRestPair Q.alpha Q.center i T z| ≤ restoreRate Q := by
  have h := Q.abs_compactPair i T (SKRow.restConfiguration ∘ z)
  have e := charge_error Q i T z
  have h₁ : Q.alpha / (n+1:ℝ) ≤ Q.alpha :=
    div_le_self Q.alpha_pos.le (by simp)
  have h₂ := Q.fieldRate_pos
  unfold restoreRate
  have h₃ := abs_sub_abs_le_abs_sub (compactRestPair Q.alpha Q.center i T z)
    (compactRestPair Q.alpha Q.center i T (SKRow.restConfiguration ∘ z))
  rw [abs_sub_comm] at h₃
  linarith

end
end SKSharp.Heat.Sites
