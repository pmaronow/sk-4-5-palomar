module
public import KKernelStart
public import KRootProductBound
public import KSecondEndBound

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem continuous_hessian_slice (β : ℝ) (μ : Paper.ParisiMeasure) (a : Paper.Overlap) :
    Continuous (fun x : ℝ => parisiHessian β μ (a,x)) :=
  (continuous_parisiHessian_all β μ).comp (continuous_const.prodMk continuous_id)

private theorem continuous_conditionalSecondDerivative_slice (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b : Paper.Overlap) (hab : a ≤ b) :
    Continuous (conditionalSecondDerivative β μ P a b) := by
  have h : Continuous (fun x : ℝ => (a,b,x)) := by fun_prop
  simpa only [Function.comp_def,max_eq_right hab] using
    (continuous_conditionalSecondDerivative_ordered β hβ μ P).comp h

private theorem conditionalDerivative_initial_lip (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b : Paper.Overlap) (hab : a ≤ b) :
    LipschitzWith (conditionalHessianBound β P).toNNReal (conditionalDerivative β μ P a b) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_conditionalDerivative β hβ μ P a b hab x).differentiableAt)
  intro x
  change ‖deriv (conditionalDerivative β μ P a b) x‖ ≤ ((conditionalHessianBound β P).toNNReal:ℝ)
  rw [(hasDerivAt_conditionalDerivative β hβ μ P a b hab x).deriv,
    Real.coe_toNNReal _ (conditionalHessianBound_nonneg β P)]
  exact conditionalSecondDerivative_bounded β μ P a b hab x

private theorem scalarMagnetization_lip (β : ℝ) (μ : Paper.ParisiMeasure) (a : Paper.Overlap) :
    LipschitzWith 1 (scalarMagnetization β μ a) := by
  have h (x : ℝ) : HasDerivAt (scalarMagnetization β μ a) (parisiHessian β μ (a,x)) x :=
    hasDerivAt_parisiGradient_spatial_all β μ a x
  apply lipschitzWith_of_nnnorm_deriv_le fun x => (h x).differentiableAt
  intro x
  change ‖deriv (scalarMagnetization β μ a) x‖ ≤ 1
  rw [(h x).deriv]
  exact norm_parisiHessian_le_one_all β μ _

theorem kernelHessianResponse_eq_root (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) :
    kernelHessianResponse β μ a b = compactTransition β μ 0 a (fun x =>
      parisiHessian β μ (a,x)*conditionalSecondDerivative β μ gradientSquare a b x) 0 := by
  have hm : Measurable (fun x => parisiHessian β μ (a,x)*conditionalSecondDerivative β μ gradientSquare a b x) :=
    ((continuous_hessian_slice β μ a).mul (continuous_conditionalSecondDerivative_slice β hβ μ gradientSquare a b hab)).measurable
  have hB (x : ℝ) : ‖parisiHessian β μ (a,x)*conditionalSecondDerivative β μ gradientSquare a b x‖ ≤
      conditionalHessianBound β gradientSquare := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_parisiHessian_le_one_all β μ _)).trans
      (conditionalSecondDerivative_bounded β μ gradientSquare a b hab x)
  rw [scalarTransition_root_expectation β hβ μ a hm hB]
  have ha : kernelLevel (a:ℝ) = a := projIcc_of_mem zero_le_one a.property
  have hb : kernelLevel (b:ℝ) = b := projIcc_of_mem zero_le_one b.property
  simp only [kernelHessianResponse,productExpectation,C_eq_hessian,kernelSampleSecond,ha,hb,max_eq_right hab]

theorem kernelHessianResponse_start_lip (β : ℝ) (hβ : β ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (μ : Paper.ParisiMeasure) (a b c : Paper.Overlap), a ≤ b → b ≤ c →
      ‖kernelHessianResponse β μ b c-kernelHessianResponse β μ a c‖ ≤ L*((b:ℝ)-a) := by
  let P := gradientSquare
  obtain ⟨K,hK⟩ := conditionalSecondDerivative_lip β hβ P
  let K' : ℝ≥0 := 14+K
  let L := (K':ℝ)^2*(2*β^2+2*β^4)+conditionalHessianBound β P*hessianTransportBound β+
    (1:ℝ)*conditionalHessianTransportBound β P
  have hL : 0 ≤ L := by
    unfold L
    have hB := conditionalHessianBound_nonneg β P
    have hT := hessianTransportBound_nonneg β
    have hU := conditionalHessianTransportBound_nonneg β P
    positivity
  refine ⟨L,hL,?_⟩
  intro μ a b c hab hbc
  rw [kernelHessianResponse_eq_root β hβ μ b c hbc,kernelHessianResponse_eq_root β hβ μ a c (hab.trans hbc)]
  let F (x : ℝ) := parisiHessian β μ (b,x)
  let G := conditionalSecondDerivative β μ P b c
  let H (x : ℝ) := parisiHessian β μ (a,x)
  let I := conditionalSecondDerivative β μ P a c
  change ‖compactTransition β μ 0 b (F*G) 0-compactTransition β μ 0 a (H*I) 0‖ ≤ _
  exact scalarRoot_product_transport_bound β hβ μ a b hab
    (L := K') (A := 1) (B := conditionalHessianBound β P)
    ((lipschitzWith_parisiHessian β hβ μ b).weaken (le_add_of_nonneg_right zero_le))
    ((hK μ b c hbc).weaken (le_add_of_nonneg_left zero_le))
    (continuous_hessian_slice β μ a).measurable
    (continuous_conditionalSecondDerivative_slice β hβ μ P a c (hab.trans hbc)).measurable
    (fun y => norm_parisiHessian_le_one_all β μ (b,y)) (conditionalSecondDerivative_bounded β μ P b c hbc)
    (fun y => norm_parisiHessian_le_one_all β μ (a,y)) (conditionalSecondDerivative_bounded β μ P a c (hab.trans hbc))
    (compactTransition_hessian_increment_bound β hβ μ a b hab)
    (conditionalSecondDerivative_transport_bound β hβ μ P a b c hab hbc)

theorem kernelHessianResponse_end_lip (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) :
    ‖kernelHessianResponse β μ a c-kernelHessianResponse β μ a b‖ ≤
      conditionalHessianEndBound β gradientSquare*((c:ℝ)-b) := by
  let P := gradientSquare
  let F (ω : Paper.BrownianSample) := C β μ a ω
  let V (ω : Paper.BrownianSample) := optimalStateReal β μ ω a
  have ha : kernelLevel (a:ℝ) = a := projIcc_of_mem zero_le_one a.property
  have hp (t : Paper.Overlap) (ht : a ≤ t) (ω : Paper.BrownianSample) :
      kernelSampleSecond β μ P a t ω = conditionalSecondDerivative β μ P a t (V ω) := by
    simp only [kernelSampleSecond,ha,show kernelLevel (t:ℝ) = t from projIcc_of_mem zero_le_one t.property,
      max_eq_right ht,V]
  have hI (t : Paper.Overlap) (ht : a ≤ t) :
      Integrable (fun ω => F ω*conditionalSecondDerivative β μ P a t (V ω)) canonicalBrownianMeasure := by
    have hm : Measurable (fun ω => F ω*conditionalSecondDerivative β μ P a t (V ω)) :=
      (measurable_C β hβ μ a.property).mul
        ((continuous_conditionalSecondDerivative_slice β hβ μ P a t ht).measurable.comp
          (measurable_optimalStateReal_time β hβ μ a.property))
    refine (integrable_const (conditionalHessianBound β P)).mono' hm.aestronglyMeasurable ?_
    exact .of_forall fun ω => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_C_le_one β μ a ω)).trans
        (conditionalSecondDerivative_bounded β μ P a t ht (V ω))
  change ‖(∫ ω, C β μ (kernelLevel (a:ℝ)) ω*kernelSampleSecond β μ P a c ω ∂canonicalBrownianMeasure)-
    (∫ ω, C β μ (kernelLevel (a:ℝ)) ω*kernelSampleSecond β μ P a b ω ∂canonicalBrownianMeasure)‖ ≤ _
  simp only [ha,hp c (hab.trans hbc),hp b hab]
  rw [←integral_sub (hI c (hab.trans hbc)) (hI b hab)]
  have hB (ω : Paper.BrownianSample) :
      ‖F ω*conditionalSecondDerivative β μ P a c (V ω)-F ω*conditionalSecondDerivative β μ P a b (V ω)‖ ≤
        conditionalHessianEndBound β P*((c:ℝ)-b) := by
    rw [←mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_C_le_one β μ a ω)).trans
      (conditionalSecondDerivative_end_bound β hβ μ P a b c hab hbc (V ω))
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := canonicalBrownianMeasure)
    (.of_forall hB)

theorem kernelSampleMagnetization_start_lip (β : ℝ) (hβ : β ≠ 0) (P : MomentPolynomial) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (μ : Paper.ParisiMeasure) (a b c : Paper.Overlap), a ≤ b → b ≤ c →
      ‖kernelSampleMagnetization β μ P b c-kernelSampleMagnetization β μ P a c‖ ≤ L*((b:ℝ)-a) := by
  let K : ℝ≥0 := 1+(conditionalHessianBound β P).toNNReal
  let L := (K:ℝ)^2*(2*β^2+2*β^4)+kernelBound β P*0+(1:ℝ)*(kernelBound β P*(β^2*Real.exp (β^2)))
  have hL : 0 ≤ L := by unfold L; have hB := kernelBound_nonneg β P; positivity
  refine ⟨L,hL,?_⟩
  intro μ a b c hab hbc
  rw [kernelSampleMagnetization_eq_root β hβ μ P b c hbc,kernelSampleMagnetization_eq_root β hβ μ P a c (hab.trans hbc)]
  let F := scalarMagnetization β μ b
  let G := conditionalDerivative β μ P b c
  let H := scalarMagnetization β μ a
  let I := conditionalDerivative β μ P a c
  have hHarg : Continuous (fun x : ℝ => (a,x)) := by fun_prop
  have hIarg : Continuous (fun x : ℝ => (a,c,x)) := by fun_prop
  have hIm : Measurable I := by
    simpa only [I,Function.comp_def] using ((continuous_conditionalDerivative β hβ μ P).comp hIarg).measurable
  have hTr (y : ℝ) : ‖compactTransition β μ a b F y-H y‖ ≤ 0*((b:ℝ)-a) := by
    dsimp only [F,H]
    rw [compactTransition_magnetization β hβ μ a b hab]
    simp
  change ‖compactTransition β μ 0 b (F*G) 0-compactTransition β μ 0 a (H*I) 0‖ ≤ _
  exact scalarRoot_product_transport_bound β hβ μ a b hab
    (L := K) (A := 1) (B := kernelBound β P)
    ((scalarMagnetization_lip β μ b).weaken (le_add_of_nonneg_right zero_le))
    ((conditionalDerivative_initial_lip β hβ μ P b c hbc).weaken (le_add_of_nonneg_left zero_le))
    ((continuous_scalarMagnetization β μ).comp hHarg).measurable hIm
    (scalarMagnetization_bound β μ b) (conditionalDerivative_bound β μ P b c)
    (scalarMagnetization_bound β μ a) (conditionalDerivative_bound β μ P a c) hTr
    (conditionalDerivative_transport_bound β hβ μ P a b c hab hbc)

end
end SKSharp.Scalar
