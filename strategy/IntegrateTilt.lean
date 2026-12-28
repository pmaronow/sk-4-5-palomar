module
public import TiltTail
public import QuantitativePaper.VectorTiltedBrownian

@[expose] public section

open MeasureTheory QuantitativePaper

namespace SKSharp.TwoCopy

theorem integrateTilt {n : ℕ} (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) {F : VectorDisorderBrownianSample n → ℝ} {K : ℝ}
    (hF : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω)
    (hsection : ∀ p : Couplings n × ℝ,
      Integrable (fun B => F (p,B)) (vectorBrownianMeasure n))
    (hbound : ∀ p : Couplings n × ℝ, (∫ B, F (p,B) ∂vectorBrownianMeasure n) ≤ K) :
    Integrable F (vectorMeasureDisorderTilt μ β t a) ∧
      (∫ ω, F ω ∂vectorMeasureDisorderTilt μ β t a) ≤ K := by
  let P := vectorMeasureOuterLaw (n := n) μ β t a
  let _ : IsProbabilityMeasure P := vectorMeasureOuterLaw_probability μ β t a ht
  let W := vectorBrownianMeasure n
  have hOuter : Integrable (fun p => ∫ B, F (p,B) ∂W) P := by
    apply (integrable_const K).mono' hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact .of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun B => hF0 (p,B))]
      exact hbound p
  have hI : Integrable F (P.prod W) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨.of_forall hsection, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hF0 _)] using hOuter
  rw [vectorMeasureDisorderTilt_eq_prod μ β t a ht]
  refine ⟨hI, ?_⟩
  rw [integral_prod F hI]
  exact (integral_mono hOuter (integrable_const K) hbound).trans_eq (by simp)

end SKSharp.TwoCopy
