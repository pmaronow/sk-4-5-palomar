module
public import ShortThermalSameTrace
public import ShortThermalTraceCost

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup Paper
open FourPapersCommon (measurable_parisiPhysicalSplitState_past)

namespace SKSharp.Thermal
noncomputable section

def coefficientSameFuture (β : ℝ) (μ : Paper.ParisiMeasure) (p u : Level) : ℝ :=
  ∫ ω, parisiHessian β μ (p,scalarField β μ p ω)*
    (scalarFutureVariance β μ p u (scalarField β μ p ω)-2*(scalarPathMagnetization β μ p ω)^2)
      ∂canonicalBrownianMeasure

theorem coefficientSameFuture_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p u : Level} (hpu : p ≤ u) : coefficientSameFuture β μ p u ≤ β^2*((u:ℝ)-p) := by
  let F := fun ω => parisiHessian β μ (p,scalarField β μ p ω)*
    (scalarFutureVariance β μ p u (scalarField β μ p ω)-2*(scalarPathMagnetization β μ p ω)^2)
  have hField : Measurable (scalarField β μ p) :=
    (measurable_parisiPhysicalSplitState_past β 0 hβ μ p).mono (canonicalBrownianFiltration.le _) le_rfl
  have hH : Measurable (fun ω => parisiHessian β μ (p,scalarField β μ p ω)) :=
    (continuous_parisiHessian_all β μ).measurable.comp (measurable_const.prodMk hField)
  have hV : Measurable (fun ω => scalarFutureVariance β μ p u (scalarField β μ p ω)) := by
    let arg : BrownianSample → Level × Level × ℝ := fun ω => (p,u,scalarField β μ p ω)
    have hArg : Measurable arg := measurable_const.prodMk (measurable_const.prodMk hField)
    change Measurable ((fun z : Level × Level × ℝ =>
      SKSharp.Scalar.conditionalMoment β μ (MvPolynomial.X 0^2) z.1 z.2.1 z.2.2) ∘ arg)
    exact (SKSharp.Scalar.continuous_conditionalMoment β μ (MvPolynomial.X 0^2)).measurable.comp hArg
  have hM := (scalarPathMagnetization_adapted β hβ μ p).mono (canonicalBrownianFiltration.le _) le_rfl
  have hFm : Measurable F := hH.mul (hV.sub ((hM.pow_const 2).const_mul 2))
  have hFi : Integrable F canonicalBrownianMeasure :=
    Integrable.of_bound hFm.aestronglyMeasurable 3 <| .of_forall fun ω => by
      let x := scalarField β μ p ω
      let m := parisiGradient β μ (p,x)
      let V := scalarFutureVariance β μ p u x
      change ‖parisiHessian β μ (p,x)*(V-2*m^2)‖ ≤ 3
      rw [norm_mul]
      have h1 := scalarFutureVariance_between β μ hpu x
      have h2 : ‖m‖^2 ≤ 1 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_parisiGradient_le_one β μ _) 2).trans_eq (one_pow _)
      have hb : ‖V-2*m^2‖ ≤ 3 := by
        refine (norm_sub_le _ _).trans ?_
        rw [Real.norm_of_nonneg h1.1, norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        linarith only [h1.2,h2]
      exact (mul_le_mul (norm_parisiHessian_le_one_all β μ _) hb (norm_nonneg _) zero_le_one)
        |>.trans_eq (one_mul _)
  calc
    _ ≤ ∫ _ : BrownianSample, β^2*((u:ℝ)-p) ∂canonicalBrownianMeasure :=
      integral_mono hFi (integrable_const _) (fun ω => diagonalFutureCoefficient_le β hβ μ hpu
        (scalarField β μ p ω))
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

theorem weightedSameLevelTrace_of_integratedSlope (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hφ : Monotone (varianceMap D)) (β : ℝ) (hβ : β ≠ 0)
    {v A G T : ℝ} (hv : 0 < v) (hA : 0 < A) (hG : 0 ≤ G)
    (hCDF : ∀ p ∈ cutoffBand v, A*(p:ℝ) ≤ cdf D p)
    (hSize : ∀ p ∈ cutoffBand v, (varianceMap D p:ℝ) ≤ G*(p:ℝ))
    (hT : (∫ p, meanHessianSquare D p ∂freeMeasure D) ≤ T) :
    (∫ p in cutoffBand v, weight v p * sameLevelTrace D β p ∂freeMeasure D) ≤
      scalarFieldSquareConstant β * (G/A*(v^2)⁻¹*T) := by
  let K := scalarFieldSquareConstant β
  let R := (K*G/A)*(v^2)⁻¹
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hR : 0 ≤ R := by positivity
  have hHi := meanHessianSquare_integrable D hN ht
  calc
    _ ≤ ∫ p in cutoffBand v, R * meanHessianSquare D p ∂freeMeasure D := by
      apply setIntegral_mono_of_nonneg _ _ (hHi.const_mul R).integrableOn
      · exact fun p _ => mul_nonneg (by unfold weight; positivity)
          (sameLevelTrace_bounds D hN ht hφ β hβ p).1
      · intro p hp
        have hp0 : 0 < (p:ℝ) := hv.trans_le hp
        have hφ0 : 0 ≤ (varianceMap D p:ℝ) := (varianceMap D p).property.1
        have hprice := scalarWeightedTrace_pointwise D hN ht hv hp hA
          (mul_nonneg hK hφ0) ((mul_le_mul_of_nonneg_left (hSize p hp) hK).trans_eq (mul_assoc ..).symm)
          (hCDF p hp)
        have he := mul_le_mul_of_nonneg_left (sameLevelTrace_bounds D hN ht hφ β hβ p).2
          (show 0 ≤ weight v p by unfold weight; positivity)
        change weight v p * sameLevelTrace D β p ≤ _
        rw [← mul_assoc] at he
        refine he.trans (hprice.trans ?_)
        unfold R
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (inv_anti₀ (sq_pos_of_pos hv) (pow_le_pow_left₀ hv.le hp 2))
          (div_nonneg (mul_nonneg hK hG) hA.le)) (meanHessianSquare_nonneg D p)
    _ = R*(∫ p in cutoffBand v, meanHessianSquare D p ∂freeMeasure D) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left ((setIntegral_le_integral hHi
      (.of_forall (meanHessianSquare_nonneg D))).trans hT) hR).trans_eq (by
        unfold R K
        ring)

end
end SKSharp.Thermal
