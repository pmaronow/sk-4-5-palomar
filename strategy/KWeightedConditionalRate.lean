module
public import KConditionalEndRates

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Thermal

set_option backward.isDefEq.respectTransparency false

theorem measurable_conditionalMoment_optimalState (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b : Paper.Overlap) :
    Measurable (fun ω : Paper.BrownianSample => conditionalMoment β μ P a b (optimalStateReal β μ ω a)) := by
  have h : Measurable (fun ω : Paper.BrownianSample => (a,b,optimalStateReal β μ ω a)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_optimalStateReal_time β hβ μ a.property))
  simpa only [Function.comp_def] using (continuous_conditionalMoment β μ P).measurable.comp h

theorem integrable_weighted_conditionalMoment (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b : Paper.Overlap) (J : Paper.BrownianSample→ℝ) (hJ : Measurable J)
    {M : ℝ} (hM : 0≤M) (hJb : ∀ ω,‖J ω‖≤M) :
    Integrable (fun ω => J ω*conditionalMoment β μ P a b (optimalStateReal β μ ω a)) canonicalBrownianMeasure := by
  refine (integrable_const (M*uniformPolynomialMomentBound β P)).mono'
    (hJ.mul (measurable_conditionalMoment_optimalState β hβ μ P a b)).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [norm_mul]
  exact mul_le_mul (hJb ω) (conditionalMoment_bound β μ P a b _) (norm_nonneg _) hM

set_option maxHeartbeats 500000 in
theorem hasDerivAt_weighted_conditionalSquare (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a : Paper.Overlap) (J : Paper.BrownianSample→ℝ) (hJ : Measurable J)
    {M : ℝ} (hM : 0≤M) (hJb : ∀ ω,‖J ω‖≤M) {q : ℝ} (hq : q∈Ioo (a:ℝ) 1) :
    HasDerivAt
      (fun v => ∫ ω,J ω*conditionalMoment β μ gradientSquare a (kernelLevel v) (optimalStateReal β μ ω a)
        ∂canonicalBrownianMeasure)
      (∫ ω,J ω*squareEndRate β μ a (kernelLevel q) (optimalStateReal β μ ω a) ∂canonicalBrownianMeasure) q := by
  let V (ω : Paper.BrownianSample) := optimalStateReal β μ ω a
  let F (v : ℝ) (ω : Paper.BrownianSample) := J ω*conditionalMoment β μ gradientSquare a (kernelLevel v) (V ω)
  let D (v : ℝ) (ω : Paper.BrownianSample) := J ω*squareEndRate β μ a (kernelLevel v) (V ω)
  let C := M*(β^2*uniformPolynomialMomentBound β hessianSquare)
  have hFm (v : ℝ) : Measurable (F v) := hJ.mul (measurable_conditionalMoment_optimalState β hβ μ _ a _)
  have hDm (v : ℝ) : Measurable (D v) :=
    hJ.mul ((measurable_conditionalMoment_optimalState β hβ μ hessianSquare a (kernelLevel v)).const_mul _)
  have hFi : Integrable (F q) canonicalBrownianMeasure :=
    integrable_weighted_conditionalMoment β hβ μ gradientSquare a (kernelLevel q) J hJ hM hJb
  have hB (v : ℝ) (ω : Paper.BrownianSample) : ‖D v ω‖≤C := by
    simp only [D,squareEndRate,norm_mul,Real.norm_of_nonneg (sq_nonneg β),C]
    exact mul_le_mul (hJb ω) (mul_le_mul_of_nonneg_left (conditionalMoment_bound β μ hessianSquare a (kernelLevel v) (V ω)) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (norm_nonneg _)) hM
  have hD (ω : Paper.BrownianSample) (v : ℝ) (hv : v∈Ioo (a:ℝ) 1) :
      HasDerivAt (fun r => F r ω) (D v ω) v :=
    (hasDerivAt_conditionalMoment_square_end β hβ μ a (V ω) hv).const_mul (J ω)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := canonicalBrownianMeasure)
    (F := F) (F' := D) (bound := fun _ => C) (isOpen_Ioo.mem_nhds hq)
    (.of_forall fun v => (hFm v).aestronglyMeasurable) hFi (hDm q).aestronglyMeasurable
    (.of_forall fun ω v _ => hB v ω) (integrable_const C) (.of_forall hD)).2

theorem weighted_conditionalMoment_increment_bound {β B : ℝ} (hβ : β≠0)
    {R : ℕ→ℝ} (hR : JetCaps β R) (hB : β^2≤B^2)
    (μ : Paper.ParisiMeasure) (P : MomentPolynomial) (a b c : Paper.Overlap) (hab : a≤b) (hbc : b≤c)
    (J : Paper.BrownianSample→ℝ) (hJ : Measurable J) {M : ℝ} (hM : 0≤M) (hJb : ∀ ω,‖J ω‖≤M) :
    let F (v : Paper.Overlap) := ∫ ω,J ω*conditionalMoment β μ P a v (optimalStateReal β μ ω a)
      ∂canonicalBrownianMeasure
    ‖F c-F b‖≤M*(jetRate B R P*((c:ℝ)-b)) := by
  intro F
  rw [show F c-F b=(∫ ω,(J ω*conditionalMoment β μ P a c (optimalStateReal β μ ω a)-
      J ω*conditionalMoment β μ P a b (optimalStateReal β μ ω a)) ∂canonicalBrownianMeasure) from
    (integral_sub (integrable_weighted_conditionalMoment β hβ μ P a c J hJ hM hJb)
      (integrable_weighted_conditionalMoment β hβ μ P a b J hJ hM hJb)).symm]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := canonicalBrownianMeasure)
    (C := M*(jetRate B R P*((c:ℝ)-b))) (.of_forall fun ω => by
      rw [←mul_sub,norm_mul]
      exact mul_le_mul (hJb ω) (hR.increment hβ μ P hB hab hbc _) (norm_nonneg _) hM)

end
end SKSharp.Scalar
