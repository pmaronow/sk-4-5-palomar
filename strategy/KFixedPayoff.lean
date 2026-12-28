module
public import KTransitionSecond

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup StochasticCalculus
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

set_option maxHeartbeats 450000

def fixedPayoffSource (β : ℝ) (μ : Paper.ParisiMeasure) (F : ℝ → ℝ) (q x : ℝ) : ℝ :=
  β^2/2*iteratedDeriv 2 F x + β^2*parisiCDF μ q*parisiGradient β μ (q,x)*deriv F x

theorem scalarTransition_fixedPayoff_increment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a c b : Paper.Overlap) (hac : a ≤ c) (hcb : c ≤ b) (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    {B₀ B₁ B₂ : ℝ} (hb₀ : ∀ x, ‖F x‖ ≤ B₀) (hb₁ : ∀ x, ‖deriv F x‖ ≤ B₁)
    (hb₂ : ∀ x, ‖iteratedDeriv 2 F x‖ ≤ B₂) (x : ℝ) :
    scalarTransitionExpectation β μ a b (hac.trans hcb) F x-
      scalarTransitionExpectation β μ a c hac F x =
      ∫ t in ((c:ℝ)-a)..((b:ℝ)-a), ∫ ω, fixedPayoffSource β μ F ((a:ℝ)+t)
        (canonicalParisiRestartState β x μ a a.property.1 t.toNNReal ω) ∂canonicalBrownianMeasure := by
  let X := canonicalParisiRestartState β x μ a a.property.1
  let d := canonicalParisiRestartDrift β x μ a a.property.1
  let hc := boundedDriftItoCharacteristics_canonicalParisiRestartState β x μ a a.property.1
  let u : ℝ → ℝ → ℝ := fun _ => F
  let l := ((c:ℝ)-a).toNNReal
  let r := ((b:ℝ)-a).toNNReal
  have hl : (l:ℝ) = (c:ℝ)-a := Real.coe_toNNReal _ (sub_nonneg.mpr (show (a:ℝ) ≤ c from hac))
  have hr : (r:ℝ) = (b:ℝ)-a := Real.coe_toNNReal _ (sub_nonneg.mpr (show (a:ℝ) ≤ b from hac.trans hcb))
  have hstep : l ≤ r := Real.toNNReal_mono (sub_le_sub_right (show (c:ℝ) ≤ b from hcb) _)
  have hB₁ := (norm_nonneg (deriv F 0)).trans (hb₁ 0)
  have hB₂ := (norm_nonneg (iteratedDeriv 2 F 0)).trans (hb₂ 0)
  have hc₁ : Continuous (deriv F) := by
    simpa only [iteratedDeriv_one] using hF.continuous_iteratedDeriv 1 (by norm_num)
  have hc₂ : Continuous (iteratedDeriv 2 F) := hF.continuous_iteratedDeriv 2 (by norm_num)
  have ut (t y : ℝ) : itoTimeDerivative u t y = 0 := by simp [itoTimeDerivative,u]
  have ux (t y : ℝ) : itoSpaceDerivative u t y = deriv F y := rfl
  have uxx (t y : ℝ) : itoSpaceSecondDerivative u t y = iteratedDeriv 2 F y := by
    rw [itoSpaceSecondDerivative,iteratedDeriv_succ,iteratedDeriv_one]
  let G (t : ℝ) (ω : Paper.BrownianSample) := fixedPayoffSource β μ F ((a:ℝ)+t) (X t.toNNReal ω)
  have harg₀ : Measurable (fun z : ℝ×Paper.BrownianSample => (z.1.toNNReal,z.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hX : Measurable (fun z : ℝ×Paper.BrownianSample => X z.1.toNNReal z.2) := by
    convert! (measurable_canonicalParisiRestartState β x μ a a.property.1).comp harg₀ using 1
  have harg : Measurable (fun z : ℝ×Paper.BrownianSample => ((a:ℝ)+z.1,X z.1.toNNReal z.2)) :=
    (measurable_const.add measurable_fst).prodMk hX
  have hm : Measurable (Function.uncurry G) :=
    (measurable_const.mul (hc₂.measurable.comp hX)).add
      (((measurable_const.mul ((parisiCDF_measurable μ).comp (measurable_const.add measurable_fst))).mul
        ((continuous_parisiGradient β μ).measurable.comp harg)).mul (hc₁.measurable.comp hX))
  have hb (t : ℝ) (ω : Paper.BrownianSample) : ‖G t ω‖ ≤ β^2/2*B₂+β^2*B₁ := by
    unfold G fixedPayoffSource
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (show 0 ≤ β^2/2 by positivity),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (parisiCDF_nonneg _ _))]
    refine add_le_add (mul_le_mul_of_nonneg_left (hb₂ _) (by positivity)) (mul_le_mul ?_ (hb₁ _) (norm_nonneg _) (sq_nonneg _))
    exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (parisiCDF_nonneg _ _))
      (norm_parisiGradient_le_one _ _ _)).trans
      ((mul_le_mul_of_nonneg_left (parisiCDF_le_one _ _) (sq_nonneg _)).trans_eq (mul_one _))
  have hGen (ω : Paper.BrownianSample) (t : ℝ) (ht : t ∈ Icc (l:ℝ) (r:ℝ)) :
      ‖Paper.hjbGenerator X d β u t ω-G t ω‖ ≤ (0:ℝ) := by
    have ht0 : 0 ≤ t := l.coe_nonneg.trans ht.1
    have ht1 : t ≤ 1 := by have h := ht.2; rw [hr] at h; linarith only [h,b.property.2,a.property.1]
    unfold Paper.hjbGenerator G fixedPayoffSource
    rw [ut,ux,uxx,show d t.toNNReal ω = β^2*parisiCDF μ ((a:ℝ)+t)*
        parisiGradient β μ ((a:ℝ)+t,X t.toNNReal ω) by
      simpa only [d,X,Real.coe_toNNReal _ ht0] using
        canonicalParisiRestartDrift_eq β x μ a a.property.1 t.toNNReal
          (by rwa [Real.coe_toNNReal _ ht0]) ω]
    have he :
        0 + deriv F (X t.toNNReal ω) *
          (β^2*parisiCDF μ ((a:ℝ)+t)*parisiGradient β μ ((a:ℝ)+t,X t.toNNReal ω)) +
            (1/2:ℝ)*iteratedDeriv 2 F (X t.toNNReal ω)*β^2 =
          β^2/2*iteratedDeriv 2 F (X t.toNNReal ω)+
            β^2*parisiCDF μ ((a:ℝ)+t)*parisiGradient β μ ((a:ℝ)+t,X t.toNNReal ω)*deriv F (X t.toNNReal ω) := by ring
    rw [he,sub_self,norm_zero]
  have hi (t : ℝ≥0) : Integrable (fun ω => u t (X t ω)) canonicalBrownianMeasure :=
    (integrable_const B₀).mono'
      (hF.continuous.measurable.comp ((hc.adapted_state t).mono (canonicalBrownianFiltration.le t)).measurable).aestronglyMeasurable
      (.of_forall fun ω => hb₀ _)
  have hxx : Continuous (fun p : ℝ×ℝ => itoSpaceSecondDerivative u p.1 p.2) := by
    simp only [uxx]
    exact hc₂.comp continuous_snd
  have hh := ito_expectation_source_error hc u
    (hF.continuous.comp continuous_snd) (fun _ => differentiable_const _) (fun _ => hF)
    (by simp only [ut,continuous_const]) (hc₁.comp continuous_snd) hxx
    l r hstep ⟨B₁,hB₁⟩ (fun _ _ x => by rw [ux]; exact hb₁ x)
    G hm (β^2/2*B₂+β^2*B₁) hb (fun _ => 0) intervalIntegrable_const
    (fun ω t ht => hGen ω t ht) (hi l) (hi r)
  rw [intervalIntegral.integral_zero] at hh
  have hz := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  rw [scalarTransition_eq_canonical β hβ μ a b (hac.trans hcb) F hF.continuous.measurable x,
    scalarTransition_eq_canonical β hβ μ a c hac F hF.continuous.measurable x]
  change (∫ ω, F (X r ω) ∂canonicalBrownianMeasure) -
    (∫ ω, F (X l ω) ∂canonicalBrownianMeasure) = ∫ t in ((c:ℝ)-a)..((b:ℝ)-a),
      ∫ ω, G t ω ∂canonicalBrownianMeasure
  rw [←hl,←hr]
  exact hz

end
end SKSharp.Scalar
