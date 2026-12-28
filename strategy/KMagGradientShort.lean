module
public import KDerivativeTransport
public import KTransitionCovarianceC1

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

def conditionalHessianBound (β : ℝ) (P : MomentPolynomial) : ℝ :=
  uniformPolynomialMomentBound β (polynomialSpatialDerivative (polynomialSpatialDerivative P))*(Real.exp (β^2))^2 +
    uniformPolynomialMomentBound β (polynomialSpatialDerivative P)*
      (β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2)

theorem conditionalHessianBound_nonneg (β : ℝ) (P : MomentPolynomial) : 0 ≤ conditionalHessianBound β P := by
  unfold conditionalHessianBound
  apply add_nonneg (mul_nonneg (uniformPolynomialMomentBound_nonneg _ _) (sq_nonneg _))
  exact mul_nonneg (uniformPolynomialMomentBound_nonneg _ _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (uniformSpatialConstant_pos β 2).le) (sq_nonneg _))

def magnetizationDerivativeSource (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a b c : Paper.Overlap) (x : ℝ) : ℝ :=
  β^2*parisiHessian β μ (b,x)*conditionalSecondDerivative β μ P b (max b c) x-
    scalarMagnetization β μ a x*flowCorrection β μ a b (conditionalDerivative β μ P b (max b c)) x

theorem magnetizationDerivativeSource_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a b c : Paper.Overlap) (x : ℝ) :
    ‖magnetizationDerivativeSource β μ P a b c x‖ ≤ β^2*conditionalHessianBound β P+
      kernelBound β P*(β^2*Real.exp (β^2)) := by
  unfold magnetizationDerivativeSource
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg β)]
    exact mul_le_mul
      (mul_le_of_le_one_right (sq_nonneg _) (norm_parisiHessian_le_one_all β μ _))
      (conditionalSecondDerivative_bounded β μ P b (max b c) (le_max_left _ _) x)
      (norm_nonneg _) (sq_nonneg _)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (scalarMagnetization_bound β μ a x)).trans
      (flowCorrection_bound β μ a b (conditionalDerivative β μ P b (max b c))
        (conditionalDerivative_bound β μ P b (max b c)) x)

theorem measurable_magnetizationDerivativeSource (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b c : Paper.Overlap) : Measurable (magnetizationDerivativeSource β μ P a b c) := by
  have harg : Continuous (fun x : ℝ => (b,c,x)) := by fun_prop
  have harg' : Continuous (fun x : ℝ => (b,max b c,x)) := by fun_prop
  have h₁ : Measurable (conditionalSecondDerivative β μ P b (max b c)) := by
    simpa only [Function.comp_def] using
      ((continuous_conditionalSecondDerivative_ordered β hβ μ P).comp harg).measurable
  have h₂ : Measurable (conditionalDerivative β μ P b (max b c)) := by
    simpa only [Function.comp_def] using ((continuous_conditionalDerivative β hβ μ P).comp harg').measurable
  have hh (q : Paper.Overlap) : Continuous (fun x : ℝ => (q,x)) := by fun_prop
  have hm : Measurable (scalarMagnetization β μ a) := ((continuous_scalarMagnetization β μ).comp (hh a)).measurable
  exact ((measurable_const.mul ((continuous_parisiHessian_all β μ).comp
    (show Continuous (fun x : ℝ => ((b:ℝ),x)) from continuous_const.prodMk continuous_id)).measurable).mul h₁).sub
    (hm.mul (measurable_flowCorrection β μ a b h₂))

theorem magnetizationDerivative_increment_approx (β : ℝ) (hβ : β ≠ 0) (P : MomentPolynomial) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Paper.ParisiMeasure) (a b c : Paper.Overlap), a ≤ b → b ≤ c →
      ∀ x : ℝ, |compactTransition β μ a b
          (fun y => scalarMagnetization β μ b y*conditionalDerivative β μ P b c y) x-
          scalarMagnetization β μ a x*conditionalDerivative β μ P a c x-
          ((b:ℝ)-a)*magnetizationDerivativeSource β μ P a b c x| ≤ K*((b:ℝ)-a)*Real.sqrt ((b:ℝ)-a) := by
  obtain ⟨L,hL⟩ := conditionalSecondDerivative_lip β hβ P
  let B : ℝ≥0 := ⟨1+conditionalHessianBound β P,add_nonneg zero_le_one (conditionalHessianBound_nonneg β P)⟩
  obtain ⟨K,hK,hC⟩ := transition_covariance_C1_quadratic β hβ B (14+L)
  refine ⟨K,hK,?_⟩
  intro μ a b c hab hbc x
  let F := scalarMagnetization β μ b
  let F₁ (y : ℝ) := parisiHessian β μ (b,y)
  let U := conditionalDerivative β μ P b c
  let N := conditionalSecondDerivative β μ P b c
  let δ := (b:ℝ)-a
  have hF (y : ℝ) : HasDerivAt F (F₁ y) y := hasDerivAt_parisiGradient_spatial_all β μ b y
  have hU : ∀ y, HasDerivAt U (N y) y := hasDerivAt_conditionalDerivative β hβ μ P b c hbc
  have hLF : LipschitzWith (14+L) F₁ := (lipschitzWith_parisiHessian β hβ μ b).weaken (le_add_of_nonneg_right zero_le)
  have hLU : LipschitzWith (14+L) N := (hL μ b c hbc).weaken (le_add_of_nonneg_left zero_le)
  have hbF (y : ℝ) : ‖F₁ y‖ ≤ B := (norm_parisiHessian_le_one_all β μ _).trans
    (le_add_of_nonneg_right (conditionalHessianBound_nonneg β P))
  have hbU (y : ℝ) : ‖N y‖ ≤ B := (conditionalSecondDerivative_bounded β μ P b c hbc y).trans
    (le_add_of_nonneg_left zero_le_one)
  have h := hC μ a b hab F F₁ U N hF hU hLF hLU hbF hbU 1 (kernelBound β P)
    (scalarMagnetization_bound β μ b) (conditionalDerivative_bound β μ P b c) x
  simp only [←compactTransition_of_le β μ hab] at h
  have hmu : compactTransition β μ a b F x = scalarMagnetization β μ a x :=
    compactTransition_magnetization β hβ μ a b hab x
  rw [hmu] at h
  have hUeq : compactTransition β μ a b U x-conditionalDerivative β μ P a c x =
      -(δ*flowCorrection β μ a b U x) :=
    conditionalDerivative_transport_increment β hβ μ P a b c hab hbc x
  convert h using 1
  unfold magnetizationDerivativeSource
  simp only [max_eq_right hbc]
  change |compactTransition β μ a b (F*U) x-scalarMagnetization β μ a x*conditionalDerivative β μ P a c x-
    δ*(β^2*F₁ x*N x-scalarMagnetization β μ a x*flowCorrection β μ a b U x)| = _
  congr 1
  linear_combination scalarMagnetization β μ a x*hUeq

end
end SKSharp.Scalar
