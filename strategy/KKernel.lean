module
public import KKernelSample
public import KIntegration

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup MvPolynomial
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

def productExpectation (f g : Paper.BrownianSample → ℝ) : ℝ :=
  ∫ ω, f ω*g ω ∂canonicalBrownianMeasure

theorem productExpectation_bound {f g : Paper.BrownianSample → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hf : ∀ ω, ‖f ω‖ ≤ A) (hg : ∀ ω, ‖g ω‖ ≤ B) :
    ‖productExpectation f g‖ ≤ A*B := by
  simpa only [productExpectation,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalBrownianMeasure) (C := A*B)
      (.of_forall fun ω => (norm_mul (f ω) (g ω)).symm ▸ mul_le_mul (hf ω) (hg ω) (norm_nonneg _) hA)

theorem continuous_productExpectation {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (f g : X → Paper.BrownianSample → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, Measurable (f x)) (hg : ∀ x, Measurable (g x))
    (bf : ∀ x ω, ‖f x ω‖ ≤ A) (bg : ∀ x ω, ‖g x ω‖ ≤ B)
    (cf : ∀ ω, Continuous (fun x => f x ω)) (cg : ∀ ω, Continuous (fun x => g x ω)) :
    Continuous (fun x => productExpectation (f x) (g x)) := by
  unfold productExpectation
  apply continuous_of_dominated (bound := fun _ => A*B)
  · exact fun x => ((hf x).mul (hg x)).aestronglyMeasurable
  · exact fun x => .of_forall fun ω => (norm_mul (f x ω) (g x ω)).symm ▸
      mul_le_mul (bf x ω) (bg x ω) (norm_nonneg _) hA
  · exact integrable_const _
  · exact .of_forall fun ω => (cf ω).mul (cg ω)

abbrev gradientSquare : MomentPolynomial := X 0 ^ 2
abbrev hessianSquare : MomentPolynomial := X 1 ^ 2

def kernelSampleProduct (β : ℝ) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (l a b : ℝ) : ℝ :=
  productExpectation (kernelSample β μ P l a) (kernelSample β μ Q l b)

def kernelSampleMagnetization (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a b : ℝ) : ℝ :=
  productExpectation (M β μ (kernelLevel a)) (kernelSample β μ P a b)

def kernelBound (β : ℝ) (P : MomentPolynomial) : ℝ :=
  uniformPolynomialMomentBound β (polynomialSpatialDerivative P)*Real.exp (β^2)

theorem kernelBound_nonneg (β : ℝ) (P : MomentPolynomial) : 0 ≤ kernelBound β P :=
  mul_nonneg (uniformPolynomialMomentBound_nonneg _ _) (Real.exp_pos _).le

theorem kernelSampleProduct_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (l a b : ℝ) : ‖kernelSampleProduct β μ P Q l a b‖ ≤ kernelBound β P*kernelBound β Q :=
  productExpectation_bound (kernelBound_nonneg β P) (kernelSample_bound β μ P l a) (kernelSample_bound β μ Q l b)

theorem continuous_kernelSampleProduct (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P Q : MomentPolynomial) :
    Continuous (fun z : ℝ×ℝ×ℝ => kernelSampleProduct β μ P Q z.1 z.2.1 z.2.2) := by
  apply continuous_productExpectation (A := kernelBound β P) (B := kernelBound β Q) (hA := kernelBound_nonneg β P)
  · exact fun z => measurable_kernelSample β hβ μ P z.1 z.2.1
  · exact fun z => measurable_kernelSample β hβ μ Q z.1 z.2.2
  · exact fun z => kernelSample_bound β μ P z.1 z.2.1
  · exact fun z => kernelSample_bound β μ Q z.1 z.2.2
  · intro ω
    convert! (continuous_kernelSample β hβ μ P ω).comp
      (show Continuous (fun z : ℝ×ℝ×ℝ => (z.1,z.2.1)) by fun_prop) using 1
  · intro ω
    convert! (continuous_kernelSample β hβ μ Q ω).comp
      (show Continuous (fun z : ℝ×ℝ×ℝ => (z.1,z.2.2)) by fun_prop) using 1

private theorem M_bound (β : ℝ) (μ : Paper.ParisiMeasure) (t : ℝ) (ω : Paper.BrownianSample) :
    ‖M β μ t ω‖ ≤ 1 := by
  rw [M,jetProcess,parisiSpatialJet_one]
  exact norm_parisiGradient_le_one β μ _

theorem continuous_kernelSampleMagnetization (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (P : MomentPolynomial) :
    Continuous (fun z : ℝ×ℝ => kernelSampleMagnetization β μ P z.1 z.2) := by
  apply continuous_productExpectation (A := 1) (B := kernelBound β P) (hA := zero_le_one)
  · intro z
    change Measurable (jetProcess β μ (0+1) (kernelLevel z.1))
    exact measurable_jetProcess_succ β hβ μ 0 (kernelLevel z.1).property
  · exact fun z => measurable_kernelSample β hβ μ P z.1 z.2
  · intro z
    exact M_bound β μ _
  · exact fun z => kernelSample_bound β μ P z.1 z.2
  · intro ω
    have htime : Continuous (fun z : ℝ×ℝ => (kernelLevel z.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    have harg : Continuous (fun z : ℝ×ℝ => ((kernelLevel z.1 : ℝ),
        optimalStateReal β μ ω (kernelLevel z.1))) := htime.prodMk
      ((continuous_optimalStateReal β μ ω).comp htime)
    change Continuous (fun z : ℝ×ℝ => parisiSpatialJet β μ (0+1) (kernelLevel z.1)
      (optimalStateReal β μ ω (kernelLevel z.1)))
    convert! (continuous_parisiSpatialJet_succ β μ 0).comp harg using 1
  · exact continuous_kernelSample β hβ μ P

def orderedCovarianceKernel (β : ℝ) (μ : Paper.ParisiMeasure) (a b : ℝ) : ℝ :=
  β^2*kernelSampleMagnetization β μ gradientSquare a b +
    β^4/2*(∫ l in (0:ℝ)..(kernelLevel a:ℝ), parisiCDF μ l*
      kernelSampleProduct β μ gradientSquare gradientSquare l a b)

def covarianceKernel (β : ℝ) (μ : Paper.ParisiMeasure) (z : ℝ×ℝ) : ℝ :=
  orderedCovarianceKernel β μ (min z.1 z.2) (max z.1 z.2)

def covarianceKernelEndSlope (β : ℝ) (μ : Paper.ParisiMeasure) (z : ℝ×ℝ) : ℝ :=
  β^4*kernelSampleMagnetization β μ hessianSquare z.1 z.2 +
    β^6/2*(∫ l in (0:ℝ)..(kernelLevel z.1:ℝ), parisiCDF μ l*
      kernelSampleProduct β μ gradientSquare hessianSquare l z.1 z.2)

theorem covarianceKernel_symm (β : ℝ) (μ : Paper.ParisiMeasure) (a b : ℝ) :
    covarianceKernel β μ (a,b) = covarianceKernel β μ (b,a) := by
  unfold covarianceKernel
  rw [min_comm b a,max_comm b a]

theorem covarianceKernel_ordered (β : ℝ) (μ : Paper.ParisiMeasure) {a b : ℝ} (hab : a ≤ b) :
    covarianceKernel β μ (a,b) = orderedCovarianceKernel β μ a b := by
  simp [covarianceKernel,min_eq_left hab,max_eq_right hab]

theorem continuous_kernelSampleProduct_primitive (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial) :
    Continuous (fun z : ℝ×ℝ => ∫ l in (0:ℝ)..(kernelLevel z.1:ℝ),
      parisiCDF μ l*kernelSampleProduct β μ P Q l z.1 z.2) := by
  have hc := continuous_kernelSampleProduct β hβ μ P Q
  have hb : Continuous (fun z : ℝ×ℝ => (kernelLevel z.1:ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  refine continuous_moving_primitive
    (fun z : ℝ×ℝ => fun l => parisiCDF μ l * kernelSampleProduct β μ P Q l z.1 z.2)
    (C := kernelBound β P*kernelBound β Q) ?_ ?_ ?_ hb
  · intro z l
    rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ l)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ l)).trans
      (kernelSampleProduct_bound β μ P Q l z.1 z.2)
  · intro z
    have h : Continuous (fun l : ℝ => kernelSampleProduct β μ P Q l z.1 z.2) := by
      convert! hc.comp (show Continuous (fun l : ℝ => (l,z.1,z.2)) by fun_prop) using 1
    exact (parisiCDF_measurable μ).mul h.measurable
  · intro l
    have h : Continuous (fun z : ℝ×ℝ => kernelSampleProduct β μ P Q l z.1 z.2) := by
      convert! hc.comp (show Continuous (fun z : ℝ×ℝ => (l,z)) by fun_prop) using 1
    exact h.const_mul _

theorem continuous_covarianceKernel (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    Continuous (covarianceKernel β μ) := by
  have h : Continuous (fun z : ℝ×ℝ => orderedCovarianceKernel β μ z.1 z.2) :=
    ((continuous_kernelSampleMagnetization β hβ μ _).const_mul (β^2)).add
      ((continuous_kernelSampleProduct_primitive β hβ μ _ _).const_mul (β^4/2))
  have harg : Continuous (fun z : ℝ×ℝ => (min z.1 z.2,max z.1 z.2)) :=
    (continuous_fst.min continuous_snd).prodMk (continuous_fst.max continuous_snd)
  unfold covarianceKernel
  convert! h.comp harg using 1

theorem continuous_covarianceKernelEndSlope (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    Continuous (covarianceKernelEndSlope β μ) :=
  ((continuous_kernelSampleMagnetization β hβ μ _).const_mul (β^4)).add
    ((continuous_kernelSampleProduct_primitive β hβ μ _ _).const_mul (β^6/2))

end
end SKSharp.Scalar
