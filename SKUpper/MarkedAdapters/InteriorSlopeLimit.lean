module
public import SKUpper.MarkedAdapters.NumeratorCovariance
import Mathlib.Analysis.Calculus.FDeriv.Measurable

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace SKUpper.Marked

theorem hasDerivWithinAt_of_interior_slope_limits (fⱼ gⱼ : ℕ → ℝ → ℝ) (f g : ℝ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hcont : ∀ j, ContinuousOn (fⱼ j) (Icc 0 1))
    (hderiv : ∀ j x, x ∈ Ioo 0 1 → HasDerivAt (fⱼ j) (gⱼ j x) x)
    (hb : ∀ j x, x ∈ Ioo 0 1 → ‖gⱼ j x‖ ≤ B)
    (hlim : ∀ x ∈ Icc 0 1, Tendsto (fun j => fⱼ j x) atTop (𝓝 (f x)))
    (hslopes : ∀ x ∈ Ioo 0 1, Tendsto (fun j => gⱼ j x) atTop (𝓝 (g x)))
    (hg : ContinuousOn g (Icc 0 1)) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 1) :
    HasDerivWithinAt f (g x₀) (Icc 0 1) x₀ := by
  let F j := (Ioo (0 : ℝ) 1).indicator (deriv (fⱼ j))
  let G := (Ioo (0 : ℝ) 1).indicator g
  have hM j : Measurable (F j) := (measurable_deriv _).indicator measurableSet_Ioo
  have hf j x (hx : x ∈ Ioo (0 : ℝ) 1) : F j x = gⱼ j x :=
    (indicator_of_mem hx _).trans (hderiv j x hx).deriv
  have hfb j x : ‖F j x‖ ≤ B := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [hf j x hx]; exact hb j x hx
    · simpa only [F, indicator_of_notMem hx, norm_zero] using hB
  have hfG x : Tendsto (fun j => F j x) atTop (𝓝 (G x)) := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simpa only [hf _ x hx, G, indicator_of_mem hx] using hslopes x hx
    · simpa only [F, G, indicator_of_notMem hx] using tendsto_const_nhds (x := (0 : ℝ))
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hinterval {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : uIcc 0 x ⊆ Icc 0 1 := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have increment (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : f x - f 0 = ∫ y in (0 : ℝ)..x, g y := by
    have hsub : Icc (0 : ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
    have hopen : Ioo (0 : ℝ) x ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hx.2
    have incrementⱼ (j : ℕ) : (∫ y in (0 : ℝ)..x, F j y) = fⱼ j x - fⱼ j 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 ((hcont j).mono hsub)
      · intro y hy
        rw [hf j y (hopen hy)]
        exact hderiv j y (hopen hy)
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
        exact Integrable.of_bound (hM j).aestronglyMeasurable B (.of_forall (hfb j))
    have hint : Tendsto (fun j => ∫ y in (0 : ℝ)..x, F j y) atTop
        (𝓝 (∫ y in (0 : ℝ)..x, G y)) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      · exact .of_forall fun j => (hM j).aestronglyMeasurable
      · exact .of_forall fun j => .of_forall fun y _ => hfb j y
      · exact intervalIntegrable_const
      · exact .of_forall fun y _ => hfG y
    rw [intervalIntegral.integral_congr_Ioo_of_le hx.1
      (fun y hy => show G y = g y from indicator_of_mem (hopen hy) _)] at hint
    simp only [incrementⱼ] at hint
    exact tendsto_nhds_unique ((hlim x hx).sub (hlim 0 h0)) hint
  let _ : Fact (x₀ ∈ Icc (0 : ℝ) 1) := ⟨hx₀⟩
  have h := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 1)
    ((hg.mono (hinterval hx₀)).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x₀) (hg x₀ hx₀)
  apply (h.const_add (f 0)).congr_of_mem _ hx₀
  intro x hx
  linarith only [increment x hx]

end SKUpper.Marked
