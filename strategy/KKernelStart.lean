module
public import KMagGradientTime
public import KKernelStartArea
public import KScalarRunPrice

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

def kernelSampleSecond (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a b : ℝ) (ω : Paper.BrownianSample) : ℝ :=
  conditionalSecondDerivative β μ P (kernelLevel a) (max (kernelLevel a) (kernelLevel b))
    (optimalStateReal β μ ω (kernelLevel a))

theorem kernelSampleSecond_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a b : ℝ) (ω : Paper.BrownianSample) :
    ‖kernelSampleSecond β μ P a b ω‖ ≤ conditionalHessianBound β P :=
  conditionalSecondDerivative_bounded β μ P _ _ (le_max_left _ _) _

theorem measurable_kernelSampleSecond (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b : ℝ) : Measurable (kernelSampleSecond β μ P a b) := by
  have h : Continuous (fun x : ℝ => (kernelLevel a,kernelLevel b,x)) := by fun_prop
  have hc := ((continuous_conditionalSecondDerivative_ordered β hβ μ P).comp h).measurable
  exact hc.comp (measurable_optimalStateReal_time β hβ μ (kernelLevel a).property)

theorem continuous_kernelSampleSecond (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (ω : Paper.BrownianSample) :
    Continuous (fun z : ℝ×ℝ => kernelSampleSecond β μ P z.1 z.2 ω) := by
  have hπ : Continuous kernelLevel := continuous_projIcc
  have h : Continuous (fun z : ℝ×ℝ => (kernelLevel z.1,kernelLevel z.2,optimalStateReal β μ ω (kernelLevel z.1))) :=
    (hπ.comp continuous_fst).prodMk ((hπ.comp continuous_snd).prodMk
      ((continuous_optimalStateReal β μ ω).comp (continuous_subtype_val.comp (hπ.comp continuous_fst))))
  simpa only [kernelSampleSecond,Function.comp_def] using (continuous_conditionalSecondDerivative_ordered β hβ μ P).comp h

def kernelHessianResponse (β : ℝ) (μ : Paper.ParisiMeasure) (a b : ℝ) : ℝ :=
  productExpectation (C β μ (kernelLevel a)) (kernelSampleSecond β μ gradientSquare a b)

theorem kernelHessianResponse_bound (β : ℝ) (μ : Paper.ParisiMeasure) (a b : ℝ) :
    ‖kernelHessianResponse β μ a b‖ ≤ conditionalHessianBound β gradientSquare := by
  simpa only [kernelHessianResponse,one_mul] using productExpectation_bound zero_le_one
    (norm_C_le_one β μ (kernelLevel a)) (kernelSampleSecond_bound β μ gradientSquare a b)

theorem continuous_kernelHessianResponse (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    Continuous (fun z : ℝ×ℝ => kernelHessianResponse β μ z.1 z.2) := by
  unfold kernelHessianResponse
  apply continuous_productExpectation (f := fun z : ℝ×ℝ => C β μ (kernelLevel z.1))
    (g := fun z : ℝ×ℝ => kernelSampleSecond β μ gradientSquare z.1 z.2)
    (A := 1) (B := conditionalHessianBound β gradientSquare) zero_le_one
  · intro z
    exact measurable_C β hβ μ (kernelLevel z.1).property
  · exact fun z => measurable_kernelSampleSecond β hβ μ gradientSquare z.1 z.2
  · exact fun z => norm_C_le_one β μ (kernelLevel z.1)
  · exact fun z => kernelSampleSecond_bound β μ gradientSquare z.1 z.2
  · intro ω
    have hπ : Continuous (fun z : ℝ×ℝ => (kernelLevel z.1:ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    simpa only [C_eq_hessian,Function.comp_def] using
      (continuous_parisiHessian_all β μ).comp (hπ.prodMk ((continuous_optimalStateReal β μ ω).comp hπ))
  · exact continuous_kernelSampleSecond β hβ μ gradientSquare

def covarianceKernelStartSlope (β : ℝ) (μ : Paper.ParisiMeasure) (z : ℝ×ℝ) : ℝ :=
  β^4*kernelHessianResponse β μ z.1 z.2+
    β^6/2*(∫ l in (0:ℝ)..(kernelLevel z.1:ℝ), parisiCDF μ l*
      kernelSampleProduct β μ gradientSquare hessianSquare l z.2 z.1)

theorem continuous_covarianceKernelStartSlope (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    Continuous (covarianceKernelStartSlope β μ) := by
  let F (z : ℝ×ℝ) (l : ℝ) := parisiCDF μ l*kernelSampleProduct β μ gradientSquare hessianSquare l z.2 z.1
  have hA (l : ℝ) : ‖parisiCDF μ l‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (parisiCDF_nonneg μ l)]
    exact parisiCDF_le_one μ l
  have hF (z : ℝ×ℝ) (l : ℝ) :
      ‖F z l‖ ≤ kernelBound β gradientSquare*kernelBound β hessianSquare := by
    rw [show F z l = _ from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA l)).trans (kernelSampleProduct_bound β μ _ _ _ _ _)
  have hm (z : ℝ×ℝ) : Measurable (F z) := by
    have harg : Continuous (fun l : ℝ => (l,z.2,z.1)) := by fun_prop
    exact (parisiCDF_measurable μ).mul
      ((continuous_kernelSampleProduct β hβ μ gradientSquare hessianSquare).comp harg).measurable
  have hc (l : ℝ) : Continuous (fun z => F z l) := by
    have harg : Continuous (fun z : ℝ×ℝ => (l,z.2,z.1)) := by fun_prop
    exact ((continuous_kernelSampleProduct β hβ μ gradientSquare hessianSquare).comp harg).const_mul _
  have hπ : Continuous (fun z : ℝ×ℝ => (kernelLevel z.1:ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  exact ((continuous_kernelHessianResponse β hβ μ).const_mul (β^4)).add
    ((continuous_moving_primitive F hF hm hc hπ).const_mul _)

theorem kernelSampleMagnetization_eq_root (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b : Paper.Overlap) (hab : a ≤ b) :
    kernelSampleMagnetization β μ P a b = compactTransition β μ 0 a
      (fun x => scalarMagnetization β μ a x*conditionalDerivative β μ P a b x) 0 := by
  let F (x : ℝ) := scalarMagnetization β μ a x*conditionalDerivative β μ P a b x
  have hF : Measurable F := by
    have h₁ : Continuous (fun x : ℝ => (a,x)) := by fun_prop
    have h₂ : Continuous (fun x : ℝ => (a,b,x)) := by fun_prop
    exact (((continuous_scalarMagnetization β μ).comp h₁).mul
      ((continuous_conditionalDerivative β hβ μ P).comp h₂)).measurable
  have hFb (x : ℝ) : ‖F x‖ ≤ kernelBound β P := by
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (scalarMagnetization_bound β μ a x)).trans
      (conditionalDerivative_bound β μ P a b x)
  rw [scalarTransition_root_expectation β hβ μ a hF hFb]
  unfold kernelSampleMagnetization kernelSample productExpectation F
  have ha : kernelLevel (a:ℝ) = a := projIcc_of_mem zero_le_one a.property
  have hb : kernelLevel (b:ℝ) = b := projIcc_of_mem zero_le_one b.property
  simp only [ha,hb,max_eq_right hab,M,jetProcess,parisiSpatialJet_one,scalarMagnetization]

theorem hasDerivAt_kernelSampleMagnetization_start (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) b) (hb : b ≤ 1) (hCDF : ContinuousAt (parisiCDF μ) a) :
    HasDerivAt (fun t => kernelSampleMagnetization β μ gradientSquare t b)
      (β^2*kernelHessianResponse β μ a b-
        (β^2/2)*parisiCDF μ a*kernelSampleProduct β μ gradientSquare gradientSquare a b a) a := by
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2.le.trans hb⟩
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨ha.1.le.trans ha.2.le,hb⟩
  let A := kernelLevel a
  let B := kernelLevel b
  have hA : (A:ℝ) = a := congrArg Subtype.val (projIcc_of_mem zero_le_one ha')
  have hB : (B:ℝ) = b := congrArg Subtype.val (projIcc_of_mem zero_le_one hb')
  have hAB : A ≤ B := by change (A:ℝ) ≤ B; rw [hA,hB]; exact ha.2.le
  have hA' : ContinuousAt (parisiCDF μ) (A:ℝ) := hA ▸ hCDF
  have hD := hasDerivAt_magnetizationDerivativeMean β hβ μ gradientSquare 0 B 0
    (show a ∈ Ioo ((0:Paper.Overlap):ℝ) (B:ℝ) from hB ▸ ha) hCDF
  have heEq : (fun t => kernelSampleMagnetization β μ gradientSquare t b) =ᶠ[𝓝 a]
      magnetizationDerivativeMean β μ gradientSquare 0 B 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
    have htp : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le.trans hb⟩
    let T : Paper.Overlap := ⟨t,htp⟩
    have hTB : T ≤ B := by change t ≤ (B:ℝ); rw [hB]; exact ht.2.le
    change kernelSampleMagnetization β μ gradientSquare (T:ℝ) b = magnetizationDerivativeMean β μ gradientSquare 0 B 0 T
    rw [←hB,kernelSampleMagnetization_eq_root β hβ μ gradientSquare T B hTB,
      magnetizationDerivativeMean_eval β μ gradientSquare 0 T B T.property.1 hTB]
  have hMain := hD.congr_of_eventuallyEq heEq
  let S := magnetizationDerivativeSource β μ gradientSquare A A B
  let C₀ (ω : Paper.BrownianSample) := C β μ A ω*kernelSampleSecond β μ gradientSquare a b ω
  let U₀ (ω : Paper.BrownianSample) :=
    kernelSample β μ gradientSquare a b ω*kernelSample β μ gradientSquare a a ω
  have hCi : Integrable C₀ canonicalBrownianMeasure :=
    (integrable_const (conditionalHessianBound β gradientSquare)).mono'
      ((measurable_C β hβ μ A.property).mul (measurable_kernelSampleSecond β hβ μ gradientSquare a b)).aestronglyMeasurable
      (.of_forall fun ω => by
        rw [show C₀ ω = _ from rfl,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_C_le_one β μ A ω)).trans
          (kernelSampleSecond_bound β μ gradientSquare a b ω))
  have hUi : Integrable U₀ canonicalBrownianMeasure :=
    (integrable_const (kernelBound β gradientSquare*kernelBound β gradientSquare)).mono'
      ((measurable_kernelSample β hβ μ _ a b).mul (measurable_kernelSample β hβ μ _ a a)).aestronglyMeasurable
      (.of_forall fun ω => by
        rw [show U₀ ω = _ from rfl,norm_mul]
        exact mul_le_mul (kernelSample_bound β μ _ a b ω) (kernelSample_bound β μ _ a a ω)
          (norm_nonneg _) (kernelBound_nonneg β _))
  have hS (ω : Paper.BrownianSample) : S (optimalStateReal β μ ω A) =
      β^2*C₀ ω-((β^2/2)*parisiCDF μ a)*U₀ ω := by
    unfold S C₀ U₀ kernelSampleSecond kernelSample
    rw [magnetizationDerivativeSource_self β hβ μ gradientSquare A B hAB hA']
    simp only [show kernelLevel a = A from rfl,show kernelLevel b = B from rfl,
      max_eq_right hAB,max_self,conditionalDerivative_gradientSquare_self β hβ μ,C_eq_hessian]
    rw [show parisiCDF μ (A:ℝ) = parisiCDF μ a by rw [hA]]
    ring
  have he : compactTransition β μ 0 A S 0 =
      β^2*kernelHessianResponse β μ a b-(β^2/2)*parisiCDF μ a*
        kernelSampleProduct β μ gradientSquare gradientSquare a b a := by
    rw [scalarTransition_root_expectation β hβ μ A
      (measurable_magnetizationDerivativeSource β hβ μ gradientSquare A A B)
      (magnetizationDerivativeSource_bound β μ gradientSquare A A B)]
    change (∫ ω, S (optimalStateReal β μ ω A) ∂canonicalBrownianMeasure) = _
    rw [funext hS]
    rw [integral_sub (hCi.const_mul _) (hUi.const_mul _),integral_const_mul,integral_const_mul]
    rfl
  change HasDerivAt _ (compactTransition β μ 0 A S 0) a at hMain
  rwa [he] at hMain

theorem covarianceKernel_start_deriv (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) b) (hb : b ≤ 1) (hCDF : ContinuousAt (parisiCDF μ) a) :
    HasDerivAt (fun t => covarianceKernel β μ (t,b)) (covarianceKernelStartSlope β μ (a,b)) a := by
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨ha.1,ha.2.trans_le hb⟩
  have haπ : (kernelLevel a:ℝ) = a :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨ha'.1.le,ha'.2.le⟩)
  have h₁ := (hasDerivAt_kernelSampleMagnetization_start β hβ μ ha hb hCDF).const_mul (β^2)
  have h₂ := (hasDerivAt_kernelArea_start β hβ μ b ha' hCDF).const_mul (β^4/2)
  have hD := h₁.add h₂
  have he : (fun t => covarianceKernel β μ (t,b)) =ᶠ[𝓝 a]
      (fun t => β^2*kernelSampleMagnetization β μ gradientSquare t b+
        β^4/2*(∫ l in (0:ℝ)..t, parisiCDF μ l*kernelSampleProduct β μ gradientSquare gradientSquare l b t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
    have htπ : (kernelLevel t:ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨ht.1.le,ht.2.le.trans hb⟩)
    rw [covarianceKernel_ordered β μ ht.2.le,orderedCovarianceKernel,htπ]
    congr 2
    apply intervalIntegral.integral_congr
    intro l _
    dsimp only
    rw [kernelSampleProduct_symm β μ gradientSquare gradientSquare l t b]
  have hh := hD.congr_of_eventuallyEq he
  convert! hh using 1
  rw [covarianceKernelStartSlope,haπ]
  ring

end
end SKSharp.Scalar
