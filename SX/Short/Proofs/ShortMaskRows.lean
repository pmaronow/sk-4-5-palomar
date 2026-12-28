module
public import SX.Short.Statements.Mask
public import SX.Short.Interface
public import UEarlyMeanInput

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open UpperFlank BudgetScale

private theorem hardStart_nonneg_aux (N : ℕ) : 0 ≤ hardStart N := by
  unfold hardStart
  positivity

private theorem clock_nonneg_aux {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 ≤ x.M := by
  have hA : 1 ≤ x.D.ρ / hardStart x.D.N := x.one
  have hpos : 0 < hardStart x.D.N := by
    rcases (hardStart_nonneg_aux x.D.N).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hA
      norm_num at hA
  have hρ : 0 ≤ x.D.ρ := by
    have := (one_le_div hpos).1 hA
    linarith
  show 0 ≤ clockMass x.D.N x.D.β x.D.ρ
  unfold clockMass fieldSpeed
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ)

private theorem earlyMeanLog_nonneg_aux (D : Trial) (j : ℕ) (k : ℝ) :
    0 ≤ earlyMeanLog D true j k := by
  unfold earlyMeanLog
  simp only [ite_true]
  exact Real.rpow_nonneg (by positivity) _

private theorem integratedVariance_nonneg_aux (D : Trial) (η : Measure Level) :
    0 ≤ integratedVariance D η := by
  unfold integratedVariance
  exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

private theorem primitive_double_aux {s : ShortScope} {n : ℕ} (x : ShortCase s n)
    {P : Level → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : x.Primitive P C) :
    x.Primitive P (2*C) := by
  have h0 : 0 ≤ C*x.M^(-(2/3:ℝ)) := mul_nonneg hC (Real.rpow_nonneg (clock_nonneg_aux x) _)
  have hsplit : 2*C*x.M^(-(2/3:ℝ)) = C*x.M^(-(2/3:ℝ)) + C*x.M^(-(2/3:ℝ)) := by ring
  exact ⟨h.meas, h.bdd, h.bv, by linarith [h.price]⟩

public theorem ShortMaskRows : SKSharp.ShortMaskRowsStatement := by
  unfold SKSharp.ShortMaskRowsStatement
  intro s n x C k G C₀ a p hC hC₀ hPr
  obtain ⟨P, hP, hread⟩ := hPr.mean
  have hC0 : 0 ≤ C := by linarith
  refine ⟨P, ?_⟩
  refine ⟨primitive_double_aux x hC0 hP, ?_⟩
  intro ζ j b hcap
  have hb : 0 ≤ b := hcap.lower
  obtain ⟨l, u, c, hrow⟩ := ShortMeanReadout.rows (hread ζ j b hcap) x.one hC₀
  obtain ⟨hint, hbound⟩ := hrow.error
  have hL : 0 ≤ earlyMeanLog x.D true j k := earlyMeanLog_nonneg_aux _ _ _
  have hV : 0 ≤ integratedVariance x.D (x.θ ζ j) := integratedVariance_nonneg_aux _ _
  have hdrop : 0 ≤ C*earlyMeanLog x.D true j k*b*integratedVariance x.D (x.θ ζ j) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC0 hL) hb) hV
  show Integrable (earlyCorrectedMean x.D P) (x.θ ζ j) ∧
    listAbs (x.θ ζ j) (earlyCorrectedMean x.D P) ≤
      2*C*earlyMeanLog x.D true j k*(earlyMeanScale x.D true j+b*integratedVariance x.D (x.θ ζ j))
  refine ⟨hint, ?_⟩
  unfold listAbs
  linarith [hbound, hdrop]

end SKSharp.Short.Proofs
