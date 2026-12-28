module
public import KConditionalSecond
public import KSemigroup

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped NNReal Topology ContDiff

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem conditionalMoment_semigroup (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    conditionalMoment β μ P a c x =
      scalarTransitionExpectation β μ a b hab (conditionalMoment β μ P b c) x := by
  simp only [funext (conditionalMoment_eq_transition β μ P b c hbc),
    conditionalMoment_eq_transition β μ P a c (hab.trans hbc)]
  have hF : Continuous (polynomialJetField β μ P c) := by
    have ha : Continuous (fun y : ℝ => ((c:ℝ),y)) := continuous_const.prodMk continuous_id
    convert! (continuous_polynomialJetField β μ P).comp ha using 1
  exact scalarTransition_semigroup β hβ μ a b c hab hbc _ hF.measurable
    (uniformPolynomialMomentBound β P) (norm_polynomialJetField_le_uniform β μ P _) x

theorem conditionalDerivative_semigroup (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    conditionalDerivative β μ P a c x = ∫ W,
      conditionalDerivative β μ P b c (parisiPhysicalRestartEndpoint β μ a b hab (x,W)) *
        scalarRestartFlowJacobian β μ a a.property.1 x W ((b:ℝ)-a) ∂canonicalWienerMeasure := by
  have h₁ := hasDerivAt_conditionalMoment β hβ μ P a c (hab.trans hbc) x
  rw [funext (conditionalMoment_semigroup β hβ μ P a b c hab hbc)] at h₁
  exact h₁.unique (hasDerivAt_scalarTransitionExpectation β hβ μ a b hab _ _
    (hasDerivAt_conditionalMoment β hβ μ P b c hbc) (conditionalMoment_bound β μ P b c)
    (conditionalDerivative_bound β μ P b c) x)

theorem conditionalSecondDerivative_bounded (β : ℝ) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b : Paper.Overlap) (hab : a ≤ b) (x : ℝ) :
    ‖conditionalSecondDerivative β μ P a b x‖ ≤
      uniformPolynomialMomentBound β (polynomialSpatialDerivative (polynomialSpatialDerivative P))*(Real.exp (β^2))^2 +
      uniformPolynomialMomentBound β (polynomialSpatialDerivative P)*
        (β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2) := by
  let q := (b:ℝ)-a
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (show (a:ℝ) ≤ b from hab),by unfold q; linarith only [b.property.2,a.property.1]⟩
  let Y (W : C(Paper.Overlap,ℝ)) := parisiPhysicalRestartEndpoint β μ a b hab (x,W)
  let J (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobian β μ a a.property.1 x W q
  let J₁ (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobianSlope β μ a a.property.1 x W q
  let P₁ := polynomialSpatialDerivative P
  let P₂ := polynomialSpatialDerivative P₁
  let E := Real.exp (β^2)
  let K := β^2*uniformSpatialConstant β 2*E^2
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (sq_nonneg _) (uniformSpatialConstant_pos _ _).le) (sq_nonneg _)
  let G (W : C(Paper.Overlap,ℝ)) := polynomialJetField β μ P₂ b (Y W)*(J W)^2+
    polynomialJetField β μ P₁ b (Y W)*J₁ W
  have hbound (W : C(Paper.Overlap,ℝ)) : ‖G W‖ ≤
      uniformPolynomialMomentBound β P₂*E^2+uniformPolynomialMomentBound β P₁*K := by
    have hj₁ : ‖J₁ W‖ ≤ K := (norm_scalarRestartFlowJacobianSlope_le β μ a a.property.1 x W hq).trans
      (mul_le_of_le_one_right hK hq.2)
    obtain ⟨hp,hj⟩ := scalarRestartFlowJacobian_pos_le β μ a a.property.1 x W q hq
    change 0 < J W at hp
    change J W ≤ E at hj
    dsimp only [G]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow,norm_mul,Real.norm_of_nonneg hp.le]
    exact add_le_add (mul_le_mul (norm_polynomialJetField_le_uniform β μ P₂ b _) (pow_le_pow_left₀ hp.le hj 2)
      (sq_nonneg _) (uniformPolynomialMomentBound_nonneg β P₂))
      (mul_le_mul (norm_polynomialJetField_le_uniform β μ P₁ b _) hj₁ (norm_nonneg _)
        (uniformPolynomialMomentBound_nonneg β P₁))
  change ‖conditionalSecondDerivative β μ P a b x‖ ≤
    uniformPolynomialMomentBound β P₂*E^2+uniformPolynomialMomentBound β P₁*K
  have hd : (b:ℝ)-a ∈ Icc (0:ℝ) 1 := hq
  simp only [conditionalSecondDerivative,scalarFutureEndpointExtended_eq β μ a b hab,
    scalarFutureJacobianExtended,projIcc_of_mem zero_le_one hd]
  change ‖∫ W, G W ∂canonicalWienerMeasure‖ ≤ _
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (.of_forall hbound)

theorem conditionalSecondDerivative_semigroup (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    let q := (b:ℝ)-a
    let Y (W : C(Paper.Overlap,ℝ)) := parisiPhysicalRestartEndpoint β μ a b hab (x,W)
    let J (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobian β μ a a.property.1 x W q
    let J₁ (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobianSlope β μ a a.property.1 x W q
    conditionalSecondDerivative β μ P a c x = ∫ W,
      conditionalSecondDerivative β μ P b c (Y W)*(J W)^2 +
        conditionalDerivative β μ P b c (Y W)*J₁ W ∂canonicalWienerMeasure := by
  have h₁ := hasDerivAt_conditionalDerivative β hβ μ P a c (hab.trans hbc) x
  rw [funext (conditionalDerivative_semigroup β hβ μ P a b c hab hbc)] at h₁
  exact h₁.unique (hasDerivAt_scalarTransitionDerivative β hβ μ a b hab _ _
    (hasDerivAt_conditionalDerivative β hβ μ P b c hbc)
    (conditionalDerivative_bound β μ P b c) (conditionalSecondDerivative_bounded β μ P b c hbc) x)

theorem contDiff_conditionalMoment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b : Paper.Overlap) (hab : a ≤ b) :
    ContDiff ℝ 2 (conditionalMoment β μ P a b) := by
  have h₁ (x : ℝ) := hasDerivAt_conditionalMoment β hβ μ P a b hab x
  have h₂ (x : ℝ) := hasDerivAt_conditionalDerivative β hβ μ P a b hab x
  rw [show (2:ℕ∞ω) = 1+1 by norm_num,contDiff_succ_iff_deriv,funext (fun x => (h₁ x).deriv)]
  refine ⟨fun x => (h₁ x).differentiableAt,by norm_num,?_⟩
  rw [contDiff_one_iff_deriv,funext (fun x => (h₂ x).deriv)]
  refine ⟨fun x => (h₂ x).differentiableAt,?_⟩
  have hh : Continuous (fun x : ℝ => (a,b,x)) := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  convert! (continuous_conditionalSecondDerivative_ordered β hβ μ P).comp hh using 1
  funext z
  simp only [Function.comp_apply,max_eq_right hab]

theorem deriv_conditionalMoment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b : Paper.Overlap) (hab : a ≤ b) :
    deriv (conditionalMoment β μ P a b) = conditionalDerivative β μ P a b :=
  funext fun x => (hasDerivAt_conditionalMoment β hβ μ P a b hab x).deriv

theorem iteratedDeriv_two_conditionalMoment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b : Paper.Overlap) (hab : a ≤ b) :
    iteratedDeriv 2 (conditionalMoment β μ P a b) = conditionalSecondDerivative β μ P a b := by
  rw [iteratedDeriv_succ,iteratedDeriv_one,deriv_conditionalMoment β hβ μ P a b hab]
  exact funext fun x => (hasDerivAt_conditionalDerivative β hβ μ P a b hab x).deriv

end
end SKSharp.Scalar
