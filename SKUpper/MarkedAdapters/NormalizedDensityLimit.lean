module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace SKUpper.Marked

theorem integrals_of_moving_probability_densities {E : Type} [MeasurableSpace E]
    {μ : Measure E} (D : ℕ → E → ℝ) (d : E → ℝ)
    (hD : ∀ l, Integrable (D l) μ) (hd : Integrable d μ) (hD₀ : ∀ l w, 0 ≤ D l w)
    (hd₀ : ∀ w, 0 ≤ d w) (hD₁ : ∀ l, (∫ w, D l w ∂μ) = 1) (hd₁ : (∫ w, d w ∂μ) = 1)
    (hlim : ∀ᵐ w ∂μ, Tendsto (fun l => D l w) atTop (𝓝 (d w)))
    (F : ℕ → E → ℝ) (f : E → ℝ) (hF : ∀ l, Measurable (F l)) (C : ℝ)
    (hB : ∀ l w, |F l w| ≤ C)
    (hFf : ∀ᵐ w ∂μ, Tendsto (fun l => F l w) atTop (𝓝 (f w))) :
    Tendsto (fun l => ∫ w, D l w * F l w ∂μ) atTop (𝓝 (∫ w, d w * f w ∂μ)) := by
  let M (l : ℕ) (w : E) := min (D l w) (d w)
  have hMm (l : ℕ) : AEStronglyMeasurable (M l) μ :=
    ((hD l).aestronglyMeasurable.aemeasurable.min hd.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hM₀ (l : ℕ) (w : E) : 0 ≤ M l w := le_min (hD₀ l w) (hd₀ w)
  have hMd (l : ℕ) (w : E) : M l w ≤ d w := min_le_right _ _
  have hMD (l : ℕ) (w : E) : M l w ≤ D l w := min_le_left _ _
  have hMi (l : ℕ) : Integrable (M l) μ := hd.mono' (hMm l) (.of_forall fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hM₀ l w)]
    exact hMd l w)
  have hMt : ∀ᵐ w ∂μ, Tendsto (fun l => M l w) atTop (𝓝 (d w)) :=
    hlim.mono fun w h => by simpa only [M, min_self] using h.min (tendsto_const_nhds (x := d w))
  have hMlim : Tendsto (fun l => ∫ w, M l w ∂μ) atTop (𝓝 1) := by
    rw [← hd₁]
    refine tendsto_integral_of_dominated_convergence d hMm hd (fun l => Filter.Eventually.of_forall
      (fun w => ?_)) hMt
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hM₀ l w)] using hMd l w
  have hMF : Tendsto (fun l => ∫ w, M l w * F l w ∂μ) atTop (𝓝 (∫ w, d w * f w ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun w => d w * C)
      (fun l => (hMm l).mul (hF l).aestronglyMeasurable) (hd.mul_const C)
      (fun l => .of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM₀ l w)]
        exact mul_le_mul (hMd l w) (hB l w) (abs_nonneg _) (hd₀ w))
      (hMt.mp (hFf.mono fun w h1 h2 => h2.mul h1))
  let E (l : ℕ) (w : E) := (D l w - M l w) * F l w
  have hEi (l : ℕ) : Integrable (E l) μ := (((hD l).sub (hMi l)).mul_const C).mono'
    (((hD l).aestronglyMeasurable.sub (hMm l)).mul (hF l).aestronglyMeasurable)
    (.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hMD l w))]
      exact mul_le_mul_of_nonneg_left (hB l w) (sub_nonneg.mpr (hMD l w)))
  have hEt : Tendsto (fun l => ∫ w, E l w ∂μ) atTop (𝓝 0) := by
    have hbound : Tendsto (fun l => (1 - ∫ w, M l w ∂μ) * C) atTop (𝓝 0) := by
      simpa only [sub_self, zero_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hMlim).mul_const C
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) hbound
    have h := norm_integral_le_of_norm_le (((hD l).sub (hMi l)).mul_const C) (f := E l)
      (.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hMD l w))]
        exact mul_le_mul_of_nonneg_left (hB l w) (sub_nonneg.mpr (hMD l w)))
    rw [integral_mul_const] at h
    simp only [Pi.sub_apply] at h
    rw [integral_sub (hD l) (hMi l), hD₁ l] at h
    exact h
  have hMFi (l : ℕ) : Integrable (fun w => M l w * F l w) μ :=
    (hd.mul_const C).mono' ((hMm l).mul (hF l).aestronglyMeasurable) (.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM₀ l w)]
      exact mul_le_mul (hMd l w) (hB l w) (abs_nonneg _) (hd₀ w))
  have hsum := hMF.add hEt
  rw [add_zero] at hsum
  apply hsum.congr
  intro l
  rw [← integral_add (hMFi l) (hEi l)]
  apply integral_congr_ae
  exact .of_forall fun w => by dsimp only [E]; ring

end SKUpper.Marked
