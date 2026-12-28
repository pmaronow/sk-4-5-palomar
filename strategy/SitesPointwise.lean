module
public import SitesScalar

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

abbrev old (z : Name O → X) : O → X := fun o => z (.inl o)

def errorTest (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (w : O → Configuration (n+1)) : ℝ :=
  |F (SKRow.restConfiguration ∘ w)-G w| + Q.alpha/(n+1:ℝ)*|G w|

lemma error_nonneg (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (w : O → Configuration (n+1)) :
    0 ≤ errorTest Q F G w := by
  have h := Q.alpha_pos
  unfold errorTest
  positivity

def markedLoss (k : ℕ) : ℝ := (1+(k:ℝ))*restoreRate Q ^ k

lemma markedLoss_nonneg (k : ℕ) : 0 ≤ markedLoss Q k := by
  have hR := zero_le_one.trans (restoreRate_ge Q)
  unfold markedLoss
  positivity

lemma marked_error (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (A : Labels) (T : CompactTree (Name O)) (z : Name O → Configuration (n+1)) :
    |compactRestPart Q.alpha Q.center F A T (SKRow.restConfiguration ∘ z) -
      compactRestPart Q.alpha Q.center G A T z| ≤ markedLoss Q A.card * errorTest Q F G (old z) := by
  let u i := compactRestPair Q.alpha Q.center i T (SKRow.restConfiguration ∘ z)
  let v i := compactRestPair Q.alpha Q.center i T z
  let f := F (SKRow.restConfiguration ∘ old z)
  let g := G (old z)
  let d := Q.alpha/(n+1:ℝ)
  let R := restoreRate Q
  let k : ℝ := A.card
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hd : 0 ≤ d := div_nonneg Q.alpha_pos.le (by positivity)
  have hR : 0 ≤ R := zero_le_one.trans (restoreRate_ge Q)
  have hu (i : ℕ) (_ : i ∈ A) : |u i| ≤ R :=
    (Q.abs_compactPair i T _).trans (by unfold R restoreRate; linarith [Q.scalarRate_pos])
  have hprod : |∏ i ∈ A, u i| ≤ R^A.card := by
    rw [Finset.abs_prod,← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hu
  have he := product_diff (restoreRate_ge Q) hd A (u := u) (v := v) hu
    (fun i _ => abs_restored Q i T z) (fun i _ => charge_error Q i T z)
  change |f*(∏ i ∈ A, u i)-g*(∏ i ∈ A, v i)| ≤ (1+k)*R^A.card*(|f-g|+d*|g|)
  calc
    _ = |(f-g)*(∏ i ∈ A, u i) + g*((∏ i ∈ A, u i)-(∏ i ∈ A, v i))| := by ring_nf
    _ ≤ |f-g| *R^A.card + |g| *(k*d*R^A.card) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hprod (abs_nonneg _))
        (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    _ ≤ _ := by
      nlinarith only [show 0 ≤ k*R^A.card*|f-g| by positivity, show 0 ≤ R^A.card*d*|g| by positivity]

end
end SKSharp.Heat.Sites
