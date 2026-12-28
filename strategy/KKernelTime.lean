module
public import KKernel

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem productExpectation_kernelSample_end_increment (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (f : Paper.BrownianSample → ℝ)
    (hf : Measurable f) {F : ℝ} (hF : 0 ≤ F) (hb : ∀ ω, ‖f ω‖ ≤ F)
    {l c b : ℝ} (hl : 0 ≤ l) (hlc : l ≤ c) (hcb : c ≤ b) (hb₁ : b ≤ 1) :
    productExpectation f (kernelSample β μ gradientSquare l b)-
      productExpectation f (kernelSample β μ gradientSquare l c) =
      ∫ t in c..b, β^2*productExpectation f (kernelSample β μ hessianSquare l t) := by
  let g (t : ℝ) (ω : Paper.BrownianSample) := f ω*(β^2*kernelSample β μ hessianSquare l t ω)
  have harg : Measurable (fun z : ℝ×Paper.BrownianSample => ((l,z.1),z.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hk : Measurable (fun z : ℝ×Paper.BrownianSample => kernelSample β μ hessianSquare l z.1 z.2) := by
    convert! (measurable_kernelSample_joint β hβ μ hessianSquare).comp harg using 1
  have hmeas : Measurable (Function.uncurry g) :=
    (hf.comp measurable_snd).mul (measurable_const.mul hk)
  have hbound (t : ℝ) (ω : Paper.BrownianSample) : ‖g t ω‖ ≤ F*(β^2*kernelBound β hessianSquare) := by
    rw [show g t ω = _ from rfl,norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg β)]
    exact mul_le_mul (hb ω) (mul_le_mul_of_nonneg_left (kernelSample_bound β μ _ _ _ _) (sq_nonneg β))
      (by positivity) hF
  have hi (t : ℝ) : Integrable (fun ω => f ω*kernelSample β μ gradientSquare l t ω)
      canonicalBrownianMeasure :=
    (integrable_const (F*kernelBound β gradientSquare)).mono'
      (hf.mul (measurable_kernelSample β hβ μ _ l t)).aestronglyMeasurable
      (.of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_mul (hb ω) (kernelSample_bound β μ _ _ _ _) (norm_nonneg _) hF)
  unfold productExpectation
  rw [←integral_sub (hi b) (hi c)]
  have he : (fun ω => f ω*kernelSample β μ gradientSquare l b ω-
      f ω*kernelSample β μ gradientSquare l c ω) = fun ω => ∫ t in c..b, g t ω := by
    funext ω
    rw [←mul_sub,kernelSample_end_increment β hβ μ ω hl hlc hcb hb₁,←intervalIntegral.integral_const_mul]
  rw [he,(bounded_source_fubini canonicalBrownianMeasure g hmeas _ hbound c b hcb).2]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [g,show (fun ω => f ω*(β^2*kernelSample β μ hessianSquare l t ω)) =
    (fun ω => β^2*(f ω*kernelSample β μ hessianSquare l t ω)) from funext fun ω => by ring,integral_const_mul]

private theorem A_norm (μ : Paper.ParisiMeasure) (l : ℝ) : ‖parisiCDF μ l‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (parisiCDF_nonneg μ l)]
  exact parisiCDF_le_one μ l

private theorem kernel_area_end_increment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {a c b : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ 1) :
    (∫ l in (0:ℝ)..a, parisiCDF μ l * kernelSampleProduct β μ gradientSquare gradientSquare l a b)-
      (∫ l in (0:ℝ)..a, parisiCDF μ l * kernelSampleProduct β μ gradientSquare gradientSquare l a c) =
      ∫ t in c..b, β^2*(∫ l in (0:ℝ)..a, parisiCDF μ l * kernelSampleProduct β μ gradientSquare hessianSquare l a t) := by
  let G (l t : ℝ) := parisiCDF μ l * kernelSampleProduct β μ gradientSquare gradientSquare l a t
  let H (l t : ℝ) := β^2*(parisiCDF μ l * kernelSampleProduct β μ gradientSquare hessianSquare l a t)
  have hG (t : ℝ) : IntervalIntegrable (fun l => G l t) volume 0 a := by
    have hc : Continuous (fun l => kernelSampleProduct β μ gradientSquare gradientSquare l a t) := by
      convert! (continuous_kernelSampleProduct β hβ μ _ _).comp
        (show Continuous (fun l : ℝ => (l,a,t)) by fun_prop) using 1
    apply (intervalIntegrable_const (c := kernelBound β gradientSquare*kernelBound β gradientSquare)).mono_fun'
      ((parisiCDF_measurable μ).mul hc.measurable).aestronglyMeasurable
    exact .of_forall fun l => by
      change ‖parisiCDF μ l*kernelSampleProduct β μ gradientSquare gradientSquare l a t‖ ≤ _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (A_norm μ l)).trans (kernelSampleProduct_bound β μ _ _ _ _ _)
  have hH : Measurable (Function.uncurry H) := by
    have hc : Continuous (fun z : ℝ×ℝ => kernelSampleProduct β μ gradientSquare hessianSquare z.1 a z.2) := by
      convert! (continuous_kernelSampleProduct β hβ μ _ _).comp
        (show Continuous (fun z : ℝ×ℝ => (z.1,a,z.2)) by fun_prop) using 1
    exact measurable_const.mul (((parisiCDF_measurable μ).comp measurable_fst).mul hc.measurable)
  have hbH (l t : ℝ) : ‖H l t‖ ≤ β^2*(kernelBound β gradientSquare*kernelBound β hessianSquare) := by
    rw [show H l t = _ from rfl,norm_mul,Real.norm_of_nonneg (sq_nonneg β),norm_mul]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (A_norm μ l)).trans
      (kernelSampleProduct_bound β μ _ _ _ _ _)) (sq_nonneg β)
  have hiH : Integrable (Function.uncurry H) ((volume.restrict (Ioc (0:ℝ) a)).prod (volume.restrict (Ioc c b))) :=
    (integrable_const _).mono' hH.aestronglyMeasurable (.of_forall fun z => hbH z.1 z.2)
  have hinc (l : ℝ) (hl : l ∈ Icc (0:ℝ) a) : G l b-G l c = ∫ t in c..b, H l t := by
    have h := productExpectation_kernelSample_end_increment β hβ μ (kernelSample β μ gradientSquare l a)
      (measurable_kernelSample β hβ μ _ l a) (kernelBound_nonneg β _) (kernelSample_bound β μ _ l a)
      hl.1 (hl.2.trans hac) hcb hb
    change kernelSampleProduct β μ gradientSquare gradientSquare l a b-
      kernelSampleProduct β μ gradientSquare gradientSquare l a c =
      ∫ t in c..b, β^2*kernelSampleProduct β μ gradientSquare hessianSquare l a t at h
    dsimp only [G,H]
    rw [←mul_sub,h,←intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  change (∫ l in (0:ℝ)..a, G l b)-(∫ l in (0:ℝ)..a, G l c) = _
  rw [←intervalIntegral.integral_sub (hG b) (hG c)]
  calc
    _ = ∫ l in (0:ℝ)..a, ∫ t in c..b, H l t := by
      apply intervalIntegral.integral_congr
      intro l hl
      rw [uIcc_of_le ha] at hl
      exact hinc l hl
    _ = ∫ t in c..b, ∫ l in (0:ℝ)..a, H l t := by
      simp only [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hcb]
      exact integral_integral_swap hiH
    _ = _ := by simp only [H,intervalIntegral.integral_const_mul]

theorem covarianceKernel_end_increment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {a c b : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ 1) :
    covarianceKernel β μ (a,b)-covarianceKernel β μ (a,c) =
      ∫ t in c..b, covarianceKernelEndSlope β μ (a,t) := by
  have hπ : (kernelLevel a : ℝ) = a := congrArg Subtype.val
    (projIcc_of_mem zero_le_one ⟨ha,hac.trans (hcb.trans hb)⟩)
  have hM (ω : Paper.BrownianSample) : ‖M β μ (kernelLevel a) ω‖ ≤ 1 := by
    rw [M,jetProcess,parisiSpatialJet_one]
    exact norm_parisiGradient_le_one β μ _
  have hm := productExpectation_kernelSample_end_increment β hβ μ (M β μ (kernelLevel a))
    (measurable_jetProcess_succ β hβ μ 0 (kernelLevel a).property) zero_le_one hM ha hac hcb hb
  change kernelSampleMagnetization β μ gradientSquare a b-kernelSampleMagnetization β μ gradientSquare a c =
    ∫ t in c..b, β^2*kernelSampleMagnetization β μ hessianSquare a t at hm
  have harea := kernel_area_end_increment β hβ μ ha hac hcb hb
  rw [covarianceKernel_ordered β μ (hac.trans hcb),covarianceKernel_ordered β μ hac]
  unfold orderedCovarianceKernel covarianceKernelEndSlope
  dsimp only
  rw [hπ]
  let F (t : ℝ) := kernelSampleMagnetization β μ hessianSquare a t
  let G (t : ℝ) := ∫ l in (0:ℝ)..a, parisiCDF μ l*kernelSampleProduct β μ gradientSquare hessianSquare l a t
  have hF : Continuous F := by
    convert! (continuous_kernelSampleMagnetization β hβ μ hessianSquare).comp
      (show Continuous (fun t : ℝ => (a,t)) by fun_prop) using 1
  have hG : Continuous G := by
    convert! (continuous_kernelSampleProduct_primitive β hβ μ gradientSquare hessianSquare).comp
      (show Continuous (fun t : ℝ => (a,t)) by fun_prop) using 1
    funext t
    simp only [G,Function.comp_apply,hπ]
  change _ = ∫ t in c..b, β^4*F t+β^6/2*G t
  rw [intervalIntegral.integral_add ((hF.intervalIntegrable c b).const_mul _)
    ((hG.intervalIntegrable c b).const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change _ - _ = β^4*(∫ t in c..b, F t)+β^6/2*(∫ t in c..b, G t)
  rw [show _ - _ = β^2*(kernelSampleMagnetization β μ gradientSquare a b-
      kernelSampleMagnetization β μ gradientSquare a c) + β^4/2*(
      (∫ l in (0:ℝ)..a, parisiCDF μ l*kernelSampleProduct β μ gradientSquare gradientSquare l a b)-
      (∫ l in (0:ℝ)..a, parisiCDF μ l*kernelSampleProduct β μ gradientSquare gradientSquare l a c)) by ring,
    hm,harea,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change β^2*(β^2*(∫ t in c..b, F t))+β^4/2*(β^2*(∫ t in c..b, G t)) = _
  ring

end
end SKSharp.Scalar
