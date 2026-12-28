module
public import KKernelTime

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem productExpectation_lip_of_kernelSample_lip {β : ℝ} (hβ : β ≠ 0)
    {μ : Paper.ParisiMeasure} {Q : MomentPolynomial} {l : ℝ} {K : ℝ≥0}
    (hK : ∀ ω : Paper.BrownianSample, LipschitzWith K (fun t => kernelSample β μ Q l t ω))
    (f : Paper.BrownianSample → ℝ) (hf : Measurable f) {A : ℝ} (hA : 0 ≤ A) (hfa : ∀ ω, ‖f ω‖ ≤ A)
    (b c : ℝ) :
    ‖productExpectation f (kernelSample β μ Q l b)-productExpectation f (kernelSample β μ Q l c)‖ ≤
      A*K*|b-c| := by
  let g (t : ℝ) (ω : Paper.BrownianSample) := f ω*kernelSample β μ Q l t ω
  have hi (t : ℝ) : Integrable (g t) canonicalBrownianMeasure :=
    (integrable_const (A*kernelBound β Q)).mono'
      (hf.mul (measurable_kernelSample β hβ μ Q l t)).aestronglyMeasurable
      (.of_forall fun ω => by
        rw [show g t ω = _ from rfl,norm_mul]
        exact mul_le_mul (hfa ω) (kernelSample_bound β μ Q l t ω) (norm_nonneg _) hA)
  have hp (ω : Paper.BrownianSample) : ‖g b ω-g c ω‖ ≤ A*K*|b-c| := by
    have hh := (hK ω).dist_le_mul b c
    rw [dist_eq_norm,Real.dist_eq] at hh
    change ‖f ω*kernelSample β μ Q l b ω-f ω*kernelSample β μ Q l c ω‖ ≤ _
    rw [←mul_sub,norm_mul]
    calc
      _ ≤ A*(K*|b-c|) := mul_le_mul (hfa ω) hh (norm_nonneg _) hA
      _ = _ := by ring
  change ‖(∫ ω, g b ω ∂canonicalBrownianMeasure)-(∫ ω, g c ω ∂canonicalBrownianMeasure)‖ ≤ _
  rw [←integral_sub (hi b) (hi c)]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := canonicalBrownianMeasure)
    (.of_forall hp)

private theorem kernelSampleProduct_primitive_lip_of_kernelSample_lip {β : ℝ} (hβ : β ≠ 0)
    {μ : Paper.ParisiMeasure} {P Q : MomentPolynomial} {K : ℝ≥0}
    (hK : ∀ l ω, LipschitzWith K (fun t => kernelSample β μ Q l t ω))
    (a b c : ℝ) :
    ‖(∫ l in (0:ℝ)..(kernelLevel a:ℝ), parisiCDF μ l*kernelSampleProduct β μ P Q l a b)-
      (∫ l in (0:ℝ)..(kernelLevel a:ℝ), parisiCDF μ l*kernelSampleProduct β μ P Q l a c)‖ ≤
      kernelBound β P*K*|b-c| := by
  let G (t l : ℝ) := parisiCDF μ l*kernelSampleProduct β μ P Q l a t
  have ha : (kernelLevel a : ℝ) ∈ Icc (0:ℝ) 1 := (kernelLevel a).property
  have hA (l : ℝ) : ‖parisiCDF μ l‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (parisiCDF_nonneg μ l)]
    exact parisiCDF_le_one μ l
  have hi (t : ℝ) : IntervalIntegrable (G t) volume 0 (kernelLevel a) := by
    have hmeas : Continuous (fun l : ℝ => kernelSampleProduct β μ P Q l a t) := by
      convert! (continuous_kernelSampleProduct β hβ μ P Q).comp
        (show Continuous (fun l : ℝ => (l,a,t)) by fun_prop) using 1
    refine (intervalIntegrable_const (c := kernelBound β P*kernelBound β Q)).mono_fun'
      ((parisiCDF_measurable μ).mul hmeas.measurable).aestronglyMeasurable (.of_forall fun l => ?_)
    change ‖parisiCDF μ l*kernelSampleProduct β μ P Q l a t‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA l)).trans (kernelSampleProduct_bound β μ P Q l a t)
  change ‖(∫ l in (0:ℝ)..(kernelLevel a:ℝ), G b l)-(∫ l in (0:ℝ)..(kernelLevel a:ℝ), G c l)‖ ≤ _
  rw [←intervalIntegral.integral_sub (hi b) (hi c)]
  have hbnd (l : ℝ) : ‖G b l-G c l‖ ≤ kernelBound β P*K*|b-c| := by
    dsimp only [G]
    rw [←mul_sub,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hA l)).trans ?_
    exact productExpectation_lip_of_kernelSample_lip hβ (hK l) (kernelSample β μ P l a)
      (measurable_kernelSample β hβ μ P l a) (kernelBound_nonneg β P) (kernelSample_bound β μ P l a) b c
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun l _ => hbnd l)).trans ?_
  rw [sub_zero,abs_of_nonneg ha.1]
  exact mul_le_of_le_one_right (by positivity [kernelBound_nonneg β P,K.coe_nonneg]) ha.2

theorem covarianceKernelEndSlope_end_lip (β : ℝ) (hβ : β ≠ 0) :
    ∃ C : ℝ≥0, ∀ (μ : Paper.ParisiMeasure) (a : ℝ),
      LipschitzWith C (fun b => covarianceKernelEndSlope β μ (a,b)) := by
  obtain ⟨K,hK⟩ := kernelSample_end_lip β hβ hessianSquare
  let L := β^4*K+β^6/2*kernelBound β gradientSquare*K
  have hL : 0 ≤ L := by unfold L; positivity [kernelBound_nonneg β gradientSquare,K.coe_nonneg]
  refine ⟨⟨L,hL⟩,fun μ a => LipschitzWith.of_dist_le_mul fun b c => ?_⟩
  have hM (ω : Paper.BrownianSample) : ‖M β μ (kernelLevel a) ω‖ ≤ 1 := by
    rw [M,jetProcess,parisiSpatialJet_one]
    exact norm_parisiGradient_le_one β μ _
  have h₁ := productExpectation_lip_of_kernelSample_lip hβ (hK μ a) (M β μ (kernelLevel a))
    (measurable_jetProcess_succ β hβ μ 0 (kernelLevel a).property) zero_le_one hM b c
  have h₂ := kernelSampleProduct_primitive_lip_of_kernelSample_lip hβ (hK μ) a b c (P := gradientSquare)
  simp only [one_mul] at h₁
  rw [dist_eq_norm,Real.dist_eq,covarianceKernelEndSlope,covarianceKernelEndSlope]
  let f (t : ℝ) := kernelSampleMagnetization β μ hessianSquare a t
  let g (t : ℝ) := ∫ l in (0:ℝ)..(kernelLevel a:ℝ), parisiCDF μ l*
    kernelSampleProduct β μ gradientSquare hessianSquare l a t
  change ‖β^4*f b+β^6/2*g b-(β^4*f c+β^6/2*g c)‖ ≤ L*|b-c|
  rw [show β^4*f b+β^6/2*g b-(β^4*f c+β^6/2*g c) = β^4*(f b-f c)+β^6/2*(g b-g c) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (show 0 ≤ β^4 by positivity),
    Real.norm_of_nonneg (show 0 ≤ β^6/2 by positivity)]
  calc
    _ ≤ β^4*(K*|b-c|)+β^6/2*(kernelBound β gradientSquare*K*|b-c|) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by unfold L; ring

theorem covarianceKernel_end_secant (β : ℝ) (hβ : β ≠ 0) :
    ∃ C : ℝ≥0, ∀ (μ : Paper.ParisiMeasure) {a c b : ℝ}, 0 ≤ a → a ≤ c → c ≤ b → b ≤ 1 →
      |covarianceKernel β μ (a,b)-covarianceKernel β μ (a,c)-covarianceKernelEndSlope β μ (a,c)*(b-c)| ≤
        C*(b-c)^2 := by
  obtain ⟨C,hC⟩ := covarianceKernelEndSlope_end_lip β hβ
  refine ⟨C,fun μ a c b ha hac hcb hb => ?_⟩
  let F t := covarianceKernelEndSlope β μ (a,t)
  have hf : Continuous F := (hC μ a).continuous
  rw [covarianceKernel_end_increment β hβ μ ha hac hcb hb]
  change |(∫ t in c..b, F t)-F c*(b-c)| ≤ _
  rw [mul_comm (F c),←smul_eq_mul,←intervalIntegral.integral_const,
    ←intervalIntegral.integral_sub (hf.intervalIntegrable c b) intervalIntegrable_const,←Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C*(b-c)) ?_).trans_eq ?_
  · intro t ht
    rw [uIoc_of_le hcb] at ht
    have hh := (hC μ a).dist_le_mul t c
    rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 c) C.coe_nonneg)
  · rw [abs_of_nonneg (sub_nonneg.mpr hcb)]
    ring

end
end SKSharp.Scalar
