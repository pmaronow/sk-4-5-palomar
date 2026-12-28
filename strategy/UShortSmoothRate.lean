module
public import UShortSmoothUnary

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1000000 in
theorem smooth_unary_approx_rate {φ : ℝ → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ)
    {H : ℝ} (hB : ∀ x, |φ x| ≤ H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, |g x| ≤ H) ∧
      (∀ x, |deriv g x| ≤ (C:ℝ)) ∧ ∀ x, |g x-φ x| ≤ (C:ℝ)*δ := by
  by_cases hC : C = 0
  · subst C
    have hConst (x : ℝ) : φ x = φ 0 := by
      have h := hφ.dist_le_mul x 0
      rw [NNReal.coe_zero,zero_mul,dist_le_zero] at h
      exact h
    refine ⟨fun _ => φ 0,contDiff_const,fun _ => hB _,?_,?_⟩
    · intro x
      simp
    · intro x
      rw [hConst x,sub_self,abs_zero,NNReal.coe_zero,zero_mul]
  have hC₀ : 0 < (C:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC)
  let f (x : ℝ) := φ x/(C:ℝ)
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    unfold f
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hC₀,NNReal.coe_one,one_mul]
    apply (div_le_iff₀ hC₀).mpr
    have h := hφ.dist_le_mul x y
    rw [Real.dist_eq] at h
    exact h.trans_eq (mul_comm _ _)
  have hfB x : |f x| ≤ H/(C:ℝ) := by
    unfold f
    rw [abs_div,abs_of_pos hC₀]
    exact div_le_div_of_nonneg_right (hB _) hC₀.le
  obtain ⟨g,hg,hgB,hgD,hgC⟩ := smooth_unary_approx hf hfB hδ
  refine ⟨fun x => (C:ℝ)*g x,contDiff_const.mul hg,?_,?_,?_⟩
  · intro x
    rw [abs_mul,abs_of_pos hC₀]
    exact (mul_le_mul_of_nonneg_left (hgB x) hC₀.le).trans_eq (by field_simp)
  · intro x
    have hD := ((hg.differentiable (by simp) x).hasDerivAt.const_mul (C:ℝ)).deriv
    rw [hD,abs_mul,abs_of_pos hC₀]
    exact mul_le_of_le_one_right hC₀.le (hgD x)
  · intro x
    have hE : (C:ℝ)*g x-φ x = (C:ℝ)*(g x-f x) := by unfold f; field_simp
    rw [hE,abs_mul,abs_of_pos hC₀]
    exact mul_le_mul_of_nonneg_left (hgC x) hC₀.le

end
end SKSharp.UpperFlank
