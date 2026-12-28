module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SKUpper.Marked

theorem withinIntegral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (F G : ℝ → Ω → ℝ) (B : Ω → ℝ) (hB : Integrable B μ)
    (hF : ∀ t ∈ Icc (0:ℝ) 1, Integrable (F t) μ)
    (hD : ∀ᵐ z ∂μ, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun r => F r z) (G t z) (Icc 0 1) t ∧ |G t z| ≤ B z)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun r => ∫ z, F r z ∂μ) (∫ z, G t z ∂μ) (Icc 0 1) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let L := 𝓝[Icc (0:ℝ) 1 \ {t}] t
  have hs : ∀ᶠ r in L, r ∈ Icc (0:ℝ) 1 \ {t} := self_mem_nhdsWithin
  let f := fun r z => slope (fun v => F v z) t r
  have hb : ∀ᶠ r in L, ∀ᵐ z ∂μ, ‖f r z‖ ≤ B z := by
    filter_upwards [hs] with r hr
    filter_upwards [hD] with z hz
    have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hz v hv).1) (fun v hv => (hz v hv).2) (convex_Icc 0 1) ht hr.1
    have hrt : r ≠ t := hr.2
    simp only [f, slope_def_field, Real.norm_eq_abs, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hrt))).2 hd
  have hm : ∀ᶠ r in L, AEStronglyMeasurable (f r) μ := by
    filter_upwards [hs] with r hr
    simpa only [f, slope_def_field, Pi.sub_apply] using ((hF r hr.1).sub (hF t ht)).div_const (r-t) |>.1
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun r => f r z) L (𝓝 (G t z)) :=
    hD.mono (fun z hz => hasDerivWithinAt_iff_tendsto_slope.mp (hz t ht).1)
  apply (tendsto_integral_filter_of_dominated_convergence B hm hb hB hlim).congr'
  filter_upwards [hs] with r hr
  simp only [f,slope_def_field,integral_div,integral_sub (hF r hr.1) (hF t ht)]

end SKUpper.Marked
