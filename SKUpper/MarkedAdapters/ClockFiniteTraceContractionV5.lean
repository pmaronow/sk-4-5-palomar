module
public import SKUpper.MarkedAdapters.FiniteClockCutCovarianceV5
public import SKUpper.Marked.Clocks
public import FourPapersCommon.FiniteCascadeTreePathCovariance

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical

namespace SKUpper.Marked.ClockRetained

private theorem finite_trace_contract {I J : Type} [Fintype I] [Fintype J]
    (a b : I → ℝ) (p : I → J → ℝ) :
    (∑ e, ((∑ i, a i * p i e)^2 - ∑ i, b i * (p i e)^2)) =
      (∑ i, ∑ j, a i * a j * ∑ e, p i e * p j e) - ∑ i, b i * ∑ e, p i e * p i e := by
  rw [Finset.sum_sub_distrib]
  congr 1
  · simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro e _
    ring
  · simp_rw [pow_two,Finset.mul_sum]
    exact Finset.sum_comm

theorem finiteClockTrace_contractV5 {m : ℕ} {d : ℕ} (T : FiniteTerminalGenealogy d)
    (coord : Fin m) (Q Δ : ℕ → ℝ) (hΔ : ∀ j, (Δ j)^2 = Q j-Q (j+1))
    {I : Type} [Fintype I] (v : I → FiniteCascadeRecordVertex T) (f h : I → ℝ) :
    let C := fun i e => finiteCascadePathCoefficient Δ coord (v i) e
    let P := fun i j => Q (finiteCascadeCommonPathDepth T (v i) (v j)) - Q d
    (∑ e, ((∑ i, f i * C i e)^2 - ∑ i, h i * (C i e)^2)) =
      (∑ i, ∑ j, f i * f j * P i j) - ∑ i, h i * P i i := by
  intro C P
  have hp (i j : I) : (∑ e, C i e * C j e) = P i j := by
    rw [show (∑ e, C i e * C j e) = _ from finiteCascadePathCoefficient_covariance Δ coord T (v i) (v j)]
    exact finiteCascadeCommonPathQuadratic_eq_clock Δ Q hΔ T (v i) (v j)
  simpa only [hp] using finite_trace_contract f h C

theorem finiteClockTrace_physicalV5 (D : Trial) (color : Fin 2) {k : ℕ} (G : OriginalTree k)
    (hmono : Monotone (extendedMean D)) {I : Type} [Fintype I]
    (v : I → FiniteCascadeRecordVertex G.tree) (f h : I → ℝ) :
    let Q := fun j => incidentVariance D * extendedMean D (G.level j)
    let Δ := fun j => Real.sqrt (Q j-Q (j+1))
    let C := fun i e => finiteCascadePathCoefficient Δ (probeSite D color) (v i) e
    let P := fun i j => incidentVariance D * extendedMean D
      (G.level (finiteCascadeCommonPathDepth G.tree (v i) (v j)))
    (∑ e, ((∑ i, f i * C i e)^2 - ∑ i, h i * (C i e)^2)) =
      (∑ i, ∑ j, f i * f j * P i j) - ∑ i, h i * P i i := by
  intro Q Δ C P
  have hΔ (j : ℕ) : (Δ j)^2 = Q j-Q (j+1) := Real.sq_sqrt (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (hmono (G.schedule.1 (Nat.le_succ j))) (incidentVariance_nonneg D)))
  have hQ : Q G.depth = 0 := by simp only [Q,G.schedule.2.2,extendedMean_zero,mul_zero]
  simpa only [hQ,sub_zero] using finiteClockTrace_contractV5 G.tree (probeSite D color) Q Δ hΔ v f h

end SKUpper.Marked.ClockRetained
