module
public import KCompactScalar

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem continuous_conditionalSquareProduct (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (c d : Paper.Overlap) :
    Continuous (conditionalSquareProduct β μ c d) := by
  let V (t : ℝ) (ω : Paper.BrownianSample) := optimalStateReal β μ ω (kernelLevel t)
  let Q (q : Paper.Overlap) (t : ℝ) (ω : Paper.BrownianSample) :=
    conditionalMoment β μ gradientSquare (kernelLevel t) (max (kernelLevel t) q) (V t ω)
  let B := uniformPolynomialMomentBound β gradientSquare
  have hπ : Continuous kernelLevel := continuous_projIcc
  have hcont (q : Paper.Overlap) (ω : Paper.BrownianSample) : Continuous (fun t => Q q t ω) := by
    have h : Continuous (fun t => (kernelLevel t,max (kernelLevel t) q,V t ω)) :=
      hπ.prodMk ((hπ.max continuous_const).prodMk
        ((continuous_optimalStateReal β μ ω).comp (continuous_subtype_val.comp hπ)))
    simpa only [Function.comp_def,Q] using (continuous_conditionalMoment β μ gradientSquare).comp h
  have hmeas (q : Paper.Overlap) (t : ℝ) : Measurable (Q q t) := by
    have h : Continuous (fun x : ℝ => (kernelLevel t,max (kernelLevel t) q,x)) := by fun_prop
    have hc : Continuous (conditionalMoment β μ gradientSquare (kernelLevel t) (max (kernelLevel t) q)) := by
      simpa only [Function.comp_def] using (continuous_conditionalMoment β μ gradientSquare).comp h
    change Measurable (fun ω => conditionalMoment β μ gradientSquare (kernelLevel t)
      (max (kernelLevel t) q) (V t ω))
    exact hc.measurable.comp (measurable_optimalStateReal_time β hβ μ (kernelLevel t).property)
  have hb (q : Paper.Overlap) (t : ℝ) (ω : Paper.BrownianSample) : ‖Q q t ω‖ ≤ B := by
    simpa only [Q,B] using conditionalMoment_bound β μ gradientSquare (kernelLevel t)
      (max (kernelLevel t) q) (V t ω)
  have h := continuous_productExpectation (f := Q c) (g := Q d) (A := B) (B := B)
    (uniformPolynomialMomentBound_nonneg β gradientSquare) (hmeas c) (hmeas d)
    (hb c) (hb d) (hcont c) (hcont d)
  unfold conditionalSquareProduct
  simpa only [productExpectation,Q,V] using h

theorem conditionalSquareProduct_increment_from_root (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (c d l : Paper.Overlap) (hlc : l ≤ c) (hld : l ≤ d)
    (hCDF : ∀ y ∈ Ioo (0:ℝ) (l:ℝ), ContinuousAt (parisiCDF μ) y) :
    conditionalSquareProduct β μ c d l - conditionalSquareProduct β μ c d 0 =
      ∫ t in (0:ℝ)..(l:ℝ), β^2*kernelSampleProduct β μ gradientSquare gradientSquare t c d := by
  have hc : Continuous (fun t : ℝ =>
      β^2*kernelSampleProduct β μ gradientSquare gradientSquare t c d) := by
    have he : Continuous (fun t : ℝ => (t,(c:ℝ),(d:ℝ))) := by fun_prop
    exact ((continuous_kernelSampleProduct β hβ μ gradientSquare gradientSquare).comp he).const_mul _
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le l.property.1
    (continuous_conditionalSquareProduct β hβ μ c d).continuousOn _ (hc.intervalIntegrable 0 l)
  intro t ht
  exact conditionalSquareProduct_deriv β hβ μ c d
    ⟨ht.1,ht.2.trans_le (le_min hlc hld)⟩ (hCDF t ht)

theorem scalarRoot_gradientSquare (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (c : Paper.Overlap) :
    conditionalMoment β μ gradientSquare 0 c 0 = Gamma β μ c := by
  let F (x : ℝ) := scalarMagnetization β μ c x ^ 2
  have hF : Measurable F := (((continuous_parisiGradient β μ).comp
    (show Continuous (fun x : ℝ => ((c:ℝ),x)) from continuous_const.prodMk continuous_id)).pow 2).measurable
  have hB (x : ℝ) : ‖F x‖ ≤ 1 := by
    unfold F scalarMagnetization
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_parisiGradient_le_one β μ _)
  have h := scalarTransition_weighted_expectation β 0 hβ μ 0 c c.property.1 F hF 1 hB
    (fun _ => 1) measurable_const 1 (by simp)
  have hzero (ω : Paper.BrownianSample) : parisiPhysicalSplitState β 0 μ (0:Paper.Overlap) ω = 0 := by
    rw [←optimalState_eq_physicalSplit β hβ μ]
    exact optimalState_initial β μ ω
  simp only [one_mul,hzero,integral_const,probReal_univ,one_smul] at h
  have hab : (0:Paper.Overlap) ≤ c := c.property.1
  rw [conditionalMoment_gradientSquare β μ 0 c hab 0,compactTransition_of_le β μ hab]
  rw [←h]
  unfold Gamma
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  dsimp only
  rw [←optimalState_eq_physicalSplit β hβ μ]
  simp [F,scalarMagnetization,M,jetProcess]

theorem conditionalSquareProduct_at_root (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (c d : Paper.Overlap) :
    conditionalSquareProduct β μ c d 0 = Gamma β μ c*Gamma β μ d := by
  have hπ : kernelLevel 0 = (0:Paper.Overlap) := projIcc_of_mem zero_le_one ⟨le_rfl,zero_le_one⟩
  have h0 : ((0:Paper.Overlap):ℝ) = 0 := rfl
  simp only [conditionalSquareProduct,hπ,h0,optimalState_initial,
    max_eq_right (show (0:Paper.Overlap) ≤ c from c.property.1),
    max_eq_right (show (0:Paper.Overlap) ≤ d from d.property.1),
    scalarRoot_gradientSquare β hβ μ,integral_const,probReal_univ,one_smul]

def conditionalSquareCovariance (β : ℝ) (μ : Paper.ParisiMeasure) (c d : Paper.Overlap) (l : ℝ) : ℝ :=
  conditionalSquareProduct β μ c d l-Gamma β μ c*Gamma β μ d

theorem conditionalSquareCovariance_primitive (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (c d l : Paper.Overlap) (hlc : l ≤ c) (hld : l ≤ d)
    (hCDF : ∀ y ∈ Ioo (0:ℝ) (l:ℝ), ContinuousAt (parisiCDF μ) y) :
    conditionalSquareCovariance β μ c d l =
      ∫ t in (0:ℝ)..(l:ℝ), β^2*kernelSampleProduct β μ gradientSquare gradientSquare t c d := by
  rw [conditionalSquareCovariance,←conditionalSquareProduct_at_root β hβ μ]
  exact conditionalSquareProduct_increment_from_root β hβ μ c d l hlc hld hCDF

theorem scalarTriangle_covariance_collapse (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s)
    (c d : Paper.Overlap) (hcd : c ≤ d)
    (hCDF : ∀ y ∈ Ioo (0:ℝ) (c:ℝ), ContinuousAt (parisiCDF μ) y)
    (hc : parisiFreeMeasure μ s {c} = 0) :
    -2*kernelSampleMagnetization β μ gradientSquare c d-
      parisiCDF μ c*conditionalSquareCovariance β μ c d c+
      (∫ l in Iio c, conditionalSquareCovariance β μ c d l ∂parisiFreeMeasure μ s) =
        -(2/β^2)*covarianceKernel β μ (c,d) := by
  let H := conditionalSquareCovariance β μ c d
  let η := parisiFreeMeasure μ s
  let f (t : ℝ) := β^2*kernelSampleProduct β μ gradientSquare gradientSquare t c d
  have hCDF' (l : Paper.Overlap) (hl : l ≤ c) : ∀ y ∈ Ioo (0:ℝ) (l:ℝ), ContinuousAt (parisiCDF μ) y :=
    fun y hy => hCDF y ⟨hy.1,hy.2.trans_le hl⟩
  have hH (l : Paper.Overlap) (hl : l ≤ c) : H l = ∫ t in (0:ℝ)..(l:ℝ), f t :=
    conditionalSquareCovariance_primitive β hβ μ c d l hl (hl.trans hcd) (hCDF' l hl)
  have hf : Continuous f := by
    have hh : Continuous (fun t : ℝ => (t,(c:ℝ),(d:ℝ))) := by fun_prop
    simpa only [f,Function.comp_def] using ((continuous_kernelSampleProduct β hβ μ gradientSquare gradientSquare).comp hh).const_mul (β^2)
  have hbound (t : ℝ) : ‖f t‖ ≤ β^2*(kernelBound β gradientSquare*kernelBound β gradientSquare) := by
    unfold f
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg β)]
    exact mul_le_mul_of_nonneg_left (kernelSampleProduct_bound β μ gradientSquare gradientSquare t c d) (sq_nonneg β)
  have hs' : Iio c =ᵐ[η] Iic c := by
    have hne : ∀ᵐ q : Paper.Overlap ∂η, q ≠ c := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using hc
    filter_upwards [hne] with q hq
    apply propext
    change q < c ↔ q ≤ c
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h hq⟩
  have he : (∫ l in Iic c, H l ∂η) = ∫ l in Iic c, (∫ t in (0:ℝ)..(l:ℝ), f t) ∂η :=
    setIntegral_congr_fun measurableSet_Iic hH
  have hcancel := covariancePrimitive_free_cancellation μ s c hs hμ f hf.measurable
    (mul_nonneg (sq_nonneg β) (mul_nonneg (kernelBound_nonneg β _) (kernelBound_nonneg β _))) hbound
  change -2*kernelSampleMagnetization β μ gradientSquare c d-parisiCDF μ c*H c+
    (∫ l in Iio c, H l ∂η) = _
  rw [Measure.restrict_congr_set hs',he,hH c le_rfl,covarianceKernel_ordered β μ (show (c:ℝ) ≤ d from hcd),
    orderedCovarianceKernel,show kernelLevel (c:ℝ) = c from projIcc_of_mem zero_le_one c.property]
  have heq (t : ℝ) : parisiCDF μ t*f t = β^2*(parisiCDF μ t*
      kernelSampleProduct β μ gradientSquare gradientSquare t c d) := by unfold f; ring
  simp_rw [heq,intervalIntegral.integral_const_mul] at hcancel
  rw [neg_mul] at hcancel
  rw [sub_eq_add_neg]
  rw [show -2*kernelSampleMagnetization β μ gradientSquare c d + -(parisiCDF μ c*(∫ t in (0:ℝ)..(c:ℝ), f t))+
      (∫ l in Iic c, (∫ t in (0:ℝ)..(l:ℝ), f t) ∂η) =
      -2*kernelSampleMagnetization β μ gradientSquare c d+
        (-(parisiCDF μ c*(∫ t in (0:ℝ)..(c:ℝ), f t))+
          (∫ l in Iic c, (∫ t in (0:ℝ)..(l:ℝ), f t) ∂η)) by ring]
  rw [hcancel]
  field_simp [hβ]
  ring

end
end SKSharp.Scalar
