module
public import Mathlib

@[expose] public section

open MeasureTheory Set

namespace SKSharp
noncomputable section

private def stepFn (v u : ℝ) : ℝ := if v ≤ u then 1 else 0

private theorem stepDist (v w a b : ℝ) :
    (∫ u in Ioc a b, |stepFn v u - stepFn w u|) ≤ |v-w| := by
  have h : (fun u => |stepFn v u - stepFn w u|) =
      (Ico (min v w) (max v w)).indicator (1 : ℝ → ℝ) := by
    funext u
    by_cases h1 : v ≤ u <;> by_cases h2 : w ≤ u <;>
      simp only [stepFn, indicator, mem_Ico, min_le_iff, lt_iff_not_ge, h1, h2] <;>
      norm_num <;> grind
  rw [h, integral_indicator_one measurableSet_Ico, measureReal_restrict_apply measurableSet_Ico]
  apply (measureReal_mono inter_subset_left (by simp [Real.volume_Ico])).trans
  rw [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr min_le_max)]
  exact le_of_eq ((max_sub_min_eq_abs v w).trans (abs_sub_comm w v))

variable {α : Type*} [MeasurableSpace α]

def imageCDF (μ : Measure α) (f : α → ℝ) (u : ℝ) : ℝ :=
  μ.real {x | f x ≤ u}

private theorem stepIntegral (μ : Measure α) {f : α → ℝ} (hf : Measurable f) (u : ℝ) :
    (∫ x, stepFn (f x) u ∂μ) = imageCDF μ f u := by
  simpa only [stepFn, imageCDF, indicator, mem_ofPred_eq, Pi.one_apply] using
    (integral_indicator_one (μ := μ) (measurableSet_le hf (measurable_const (a := u))))

private theorem stepIntegrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun x => stepFn (f x) (g x)) μ := by
  have he : (fun x => stepFn (f x) (g x)) =
      {x | f x ≤ g x}.indicator (fun _ => (1:ℝ)) := by
    funext x
    simp only [stepFn, indicator, mem_ofPred_eq]
  rw [he]
  exact (integrable_const _).indicator (measurableSet_le hf hg)

theorem cdfTransport (μ : Measure α) [IsFiniteMeasure μ] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun x => |f x - g x|) μ)
    {a b : ℝ} {S : Set α} (hs : MeasurableSet S)
    (localize : ∀ x, x ∉ S → ∀ u ∈ Ioc a b, (f x ≤ u ↔ g x ≤ u)) :
    (∫ u in Ioc a b, |imageCDF μ f u - imageCDF μ g u|) ≤
      ∫ x in S, |f x - g x| ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  let H (u : ℝ) (x : α) := stepFn (f x) u - stepFn (g x) u
  have hH : Integrable (Function.uncurry H) (ν.prod μ) :=
    (stepIntegrable (hf.comp measurable_snd) measurable_fst).sub
      (stepIntegrable (hg.comp measurable_snd) measurable_fst)
  have hA : Integrable (Function.uncurry (fun u x => |H u x|)) (ν.prod μ) := hH.abs
  have hEq (u : ℝ) : imageCDF μ f u - imageCDF μ g u = ∫ x, H u x ∂μ := by
    rw [← stepIntegral μ hf u, ← stepIntegral μ hg u,
      ← integral_sub (stepIntegrable hf measurable_const) (stepIntegrable hg measurable_const)]
  simp_rw [hEq]
  calc
    _ ≤ ∫ u, ∫ x, |H u x| ∂μ ∂ν := by
      apply integral_mono hH.integral_prod_left.abs hA.integral_prod_left
      intro u
      change |∫ x, H u x ∂μ| ≤ ∫ x, |H u x| ∂μ
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (H u)
    _ = ∫ x, ∫ u, |H u x| ∂ν ∂μ := integral_integral_swap hA
    _ ≤ ∫ x, S.indicator (fun x => |f x - g x|) x ∂μ := by
      apply integral_mono hA.integral_prod_right (hi.indicator hs)
      intro x
      change (∫ u, |H u x| ∂ν) ≤ S.indicator (fun z => |f z - g z|) x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact stepDist (f x) (g x) a b
      · rw [indicator_of_notMem hx]
        have he : (fun u => |H u x|) =ᵐ[ν] (fun _ => 0) := by
          filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
            with u hu
          simp [H, stepFn, localize x hx u hu]
        rw [integral_congr_ae he, integral_zero]
    _ = _ := integral_indicator hs

end
end SKSharp
