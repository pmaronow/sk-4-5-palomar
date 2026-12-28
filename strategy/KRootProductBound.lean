module
public import KFlowTransportBound

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

theorem scalarRoot_product_transport_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) {F G H I : ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) (hG : LipschitzWith L G) (hH : Measurable H) (hI : Measurable I)
    {A B T U : ℝ} (hFb : ∀ y, ‖F y‖ ≤ A) (hGb : ∀ y, ‖G y‖ ≤ B)
    (hHb : ∀ y, ‖H y‖ ≤ A) (hIb : ∀ y, ‖I y‖ ≤ B)
    (hT : ∀ y, ‖compactTransition β μ a b F y-H y‖ ≤ T*((b:ℝ)-a))
    (hU : ∀ y, ‖compactTransition β μ a b G y-I y‖ ≤ U*((b:ℝ)-a)) :
    ‖compactTransition β μ 0 b (F*G) 0-compactTransition β μ 0 a (H*I) 0‖ ≤
      ((L:ℝ)^2*(2*β^2+2*β^4)+B*T+A*U)*((b:ℝ)-a) := by
  let δ := (b:ℝ)-a
  have hA := (norm_nonneg (F 0)).trans (hFb 0)
  have hB := (norm_nonneg (G 0)).trans (hGb 0)
  have hFGb (y : ℝ) : ‖(F*G) y‖ ≤ A*B := by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hFb y) (hGb y) (norm_nonneg _) hA
  have hHIb (y : ℝ) : ‖(H*I) y‖ ≤ A*B := by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hHb y) (hIb y) (norm_nonneg _) hA
  have hpoint (y : ℝ) : ‖compactTransition β μ a b (F*G) y-(H*I) y‖ ≤
      ((L:ℝ)^2*(2*β^2+2*β^4)+B*T+A*U)*δ := by
    let F₀ := compactTransition β μ a b F y
    let G₀ := compactTransition β μ a b G y
    let Z := compactTransition β μ a b (F*G) y-F₀*G₀
    have hZ : ‖Z‖ ≤ (L:ℝ)^2*(2*β^2+2*β^4)*δ := by
      simpa only [Z,F₀,G₀,δ,Real.norm_eq_abs] using
        compactTransition_covariance_lip_bound β hβ μ a b hab hF hG hFb hGb y
    have he : compactTransition β μ a b (F*G) y-(H*I) y =
        Z+(F₀-H y)*G₀+H y*(G₀-I y) := by simp only [Z,Pi.mul_apply]; ring
    have hT₀ : 0 ≤ T*δ := (norm_nonneg _).trans (hT y)
    rw [he]
    have h₁ : ‖(F₀-H y)*G₀‖ ≤ (T*δ)*B := by
      rw [norm_mul]
      exact mul_le_mul (hT y) (compactTransition_bound β μ a b hGb y) (norm_nonneg _) hT₀
    have h₂ : ‖H y*(G₀-I y)‖ ≤ A*(U*δ) := by
      rw [norm_mul]
      exact mul_le_mul (hHb y) (hU y) (norm_nonneg _) hA
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hZ h₁)) h₂)).trans_eq (by ring)
  have hFGm : Measurable (F*G) := hF.continuous.measurable.mul hG.continuous.measurable
  have hHIm : Measurable (H*I) := hH.mul hI
  rw [compactTransition_semigroup β hβ μ 0 a b a.property.1 hab hFGm hFGb,
    ←compactTransition_sub β μ 0 a (measurable_compactTransition β hβ μ a b hFGm) hHIm
      (compactTransition_bound β μ a b hFGb) hHIb]
  exact compactTransition_bound β μ 0 a hpoint 0

end
end SKSharp.Scalar
