module
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff Convolution

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 900000 in
theorem smooth_unary_approx {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ)
    {H : ℝ} (hB : ∀ x, |φ x| ≤ H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, |g x| ≤ H) ∧
      (∀ x, |deriv g x| ≤ 1) ∧ ∀ x, |g x-φ x| ≤ δ := by
  let b : ContDiffBump (0 : ℝ) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let ψ := b.normed volume
  let g := ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hg : ContDiff ℝ ∞ g :=
    b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hφ.continuous.locallyIntegrable
  have hi (x : ℝ) : Integrable (fun y => ψ y*φ (x-y)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact b.continuous_normed.mul (hφ.continuous.comp (continuous_const.sub continuous_id))
    · exact b.hasCompactSupport_normed.mul_right
  have hψ (y : ℝ) : 0 ≤ ψ y := b.nonneg_normed y
  have hmass : (∫ y,ψ y) = 1 := b.integral_normed
  refine ⟨g,hg,?_,?_,?_⟩
  · intro x
    change |∫ y,ψ y*φ (x-y)| ≤ H
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ y,ψ y*H := norm_integral_le_of_norm_le (b.integrable_normed.mul_const _)
        (.of_forall fun y => by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hψ y)]
          exact mul_le_mul_of_nonneg_left (hB _) (hψ y))
      _ = H := by rw [integral_mul_const,hmass,one_mul]
  · intro x
    rw [← Real.norm_eq_abs]
    apply norm_deriv_le_of_lip' zero_le_one
    filter_upwards with t
    change ‖(∫ y,ψ y*φ (t-y))-(∫ y,ψ y*φ (x-y))‖ ≤ 1*‖t-x‖
    rw [← integral_sub (hi t) (hi x)]
    calc
      _ ≤ ∫ y,ψ y*(1*‖t-x‖) := norm_integral_le_of_norm_le (b.integrable_normed.mul_const _)
        (.of_forall fun y => by
          rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hψ y)]
          apply mul_le_mul_of_nonneg_left _ (hψ y)
          have h := hφ.dist_le_mul (t-y) (x-y)
          rw [dist_sub_right] at h
          simpa only [Real.dist_eq,Real.norm_eq_abs,NNReal.coe_one] using h)
      _ = _ := by rw [integral_mul_const,hmass,one_mul]
  · intro x
    rw [← Real.dist_eq]
    apply b.dist_normed_convolution_le hφ.continuous.aestronglyMeasurable
    intro y hy
    simpa only [NNReal.coe_one,one_mul] using (hφ.dist_le_mul y x).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le (by positivity))

end
end SKSharp.UpperFlank
