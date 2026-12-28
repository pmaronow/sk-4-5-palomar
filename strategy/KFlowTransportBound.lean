module
public import KMagGradientShort
public import KTransitionLipBound

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon MvPolynomial
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem conditionalDerivative_transport_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    ‖compactTransition β μ a b (conditionalDerivative β μ P b c) x-
      conditionalDerivative β μ P a c x‖ ≤
        (kernelBound β P*(β^2*Real.exp (β^2)))*((b:ℝ)-a) := by
  rw [conditionalDerivative_transport_increment β hβ μ P a b c hab hbc,norm_neg,norm_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  exact (mul_le_mul_of_nonneg_left (flowCorrection_bound β μ a b _
    (conditionalDerivative_bound β μ P b c) x) (sub_nonneg.mpr hab)).trans_eq (mul_comm _ _)

def conditionalHessianTransportBound (β : ℝ) (P : MomentPolynomial) : ℝ :=
  conditionalHessianBound β P*(β^2*Real.exp (β^2)*(1+Real.exp (β^2)))+
    kernelBound β P*(β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2)

theorem conditionalHessianTransportBound_nonneg (β : ℝ) (P : MomentPolynomial) :
    0 ≤ conditionalHessianTransportBound β P := by
  unfold conditionalHessianTransportBound
  have hB₁ := kernelBound_nonneg β P
  have hB₂ := conditionalHessianBound_nonneg β P
  have hU := (uniformSpatialConstant_pos β 2).le
  positivity

theorem conditionalSecondDerivative_transport_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    ‖compactTransition β μ a b (conditionalSecondDerivative β μ P b c) x-
      conditionalSecondDerivative β μ P a c x‖ ≤ conditionalHessianTransportBound β P*((b:ℝ)-a) := by
  let δ := (b:ℝ)-a
  let Y (W : C(Paper.Overlap,ℝ)) := parisiPhysicalRestartEndpoint β μ a b hab (x,W)
  let J (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobian β μ a a.property.1 x W δ
  let J₁ (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobianSlope β μ a a.property.1 x W δ
  let N := conditionalSecondDerivative β μ P b c
  let U := conditionalDerivative β μ P b c
  let B := conditionalHessianTransportBound β P
  have hδ : δ ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hab,by unfold δ; linarith only [b.property.2,a.property.1]⟩
  have hYm : Measurable Y :=
    (measurable_parisiPhysicalRestartEndpoint β hβ μ a b hab).comp (measurable_const.prodMk measurable_id)
  have hJm : Measurable J := measurable_scalarRestartFlowJacobian β hβ μ a a.property.1 x δ hδ.1
  have hJ₁m : Measurable J₁ := measurable_scalarRestartJacobianSlope β hβ μ a x hδ
  have harg : Continuous (fun y : ℝ => (b,c,y)) := by fun_prop
  have hUm : Measurable U := by
    simpa only [U,Function.comp_def] using ((continuous_conditionalDerivative β hβ μ P).comp harg).measurable
  have hNm : Measurable N := by
    simpa only [N,Function.comp_def,max_eq_right hbc] using ((continuous_conditionalSecondDerivative_ordered β hβ μ P).comp harg).measurable
  have hUb (y : ℝ) : ‖U y‖ ≤ kernelBound β P := conditionalDerivative_bound β μ P b c y
  have hNb (y : ℝ) : ‖N y‖ ≤ conditionalHessianBound β P := conditionalSecondDerivative_bounded β μ P b c hbc y
  have hJb (W : C(Paper.Overlap,ℝ)) : ‖J W‖ ≤ Real.exp (β^2) := by
    obtain ⟨hp,hb'⟩ := scalarRestartFlowJacobian_pos_le β μ a a.property.1 x W δ hδ
    rw [Real.norm_of_nonneg (show 0 ≤ J W from hp.le)]
    exact hb'
  have hJ₁b (W : C(Paper.Overlap,ℝ)) : ‖J₁ W‖ ≤ β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2*δ :=
    norm_scalarRestartFlowJacobianSlope_le β μ a a.property.1 x W hδ
  have hJdiff (W : C(Paper.Overlap,ℝ)) : ‖1-(J W)^2‖ ≤ β^2*Real.exp (β^2)*(1+Real.exp (β^2))*δ := by
    rw [show 1-(J W)^2 = -(J W-1)*(1+J W) by ring,norm_mul,norm_neg,
      show J W-1 = δ*flowIncrementFactor β μ a b x W from
        scalarRestartFlowJacobian_sub_eq_incrementFactor β μ a b hab x W,norm_mul,
      Real.norm_of_nonneg hδ.1]
    have h1 : ‖(1:ℝ)+J W‖ ≤ 1+Real.exp (β^2) :=
      (norm_add_le _ _).trans (add_le_add (by simp : ‖(1:ℝ)‖ ≤ 1) (hJb W))
    have hk : 0 ≤ δ*(β^2*Real.exp (β^2)) := mul_nonneg hδ.1 (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (flowIncrementFactor_bound β μ a b x W) hδ.1)
      h1 (norm_nonneg _) hk).trans_eq ?_
    ring
  let R (W : C(Paper.Overlap,ℝ)) := N (Y W)*(1-(J W)^2)-U (Y W)*J₁ W
  have hRb (W : C(Paper.Overlap,ℝ)) : ‖R W‖ ≤ B*δ := by
    unfold R
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul]
    refine (add_le_add (mul_le_mul (hNb _) (hJdiff W) (norm_nonneg _) (conditionalHessianBound_nonneg β P))
      (mul_le_mul (hUb _) (hJ₁b W) (norm_nonneg _) (kernelBound_nonneg β P))).trans_eq ?_
    unfold B conditionalHessianTransportBound
    ring
  have hAi : Integrable (fun W => N (Y W)) canonicalWienerMeasure :=
    (integrable_const (conditionalHessianBound β P)).mono' (hNm.comp hYm).aestronglyMeasurable
      (.of_forall fun W => hNb (Y W))
  have hRi : Integrable R canonicalWienerMeasure :=
    (integrable_const (B*δ)).mono' (((hNm.comp hYm).mul (measurable_const.sub (hJm.pow_const 2))).sub
      ((hUm.comp hYm).mul hJ₁m)).aestronglyMeasurable (.of_forall hRb)
  rw [compactTransition_of_le β μ hab,conditionalSecondDerivative_semigroup β hβ μ P a b c hab hbc,
    scalarTransitionExpectation]
  have hE (W : C(Paper.Overlap,ℝ)) : N (Y W)*(J W)^2+U (Y W)*J₁ W = N (Y W)-R W := by unfold R; ring
  change ‖(∫ W, N (Y W) ∂canonicalWienerMeasure)-
    (∫ W, N (Y W)*(J W)^2+U (Y W)*J₁ W ∂canonicalWienerMeasure)‖ ≤ _
  simp_rw [hE]
  rw [integral_sub hAi hRi,sub_sub_cancel]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure)
    (.of_forall hRb)

def hessianTransportBound (β : ℝ) : ℝ :=
  β^2*(uniformPolynomialMomentBound β (momentDrift0 (X 1))+
    uniformPolynomialMomentBound β (momentDrift1 (X 1)))

theorem hessianTransportBound_nonneg (β : ℝ) : 0 ≤ hessianTransportBound β :=
  mul_nonneg (sq_nonneg _) (add_nonneg (uniformPolynomialMomentBound_nonneg _ _) (uniformPolynomialMomentBound_nonneg _ _))

theorem compactTransition_hessian_increment_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (x : ℝ) :
    ‖compactTransition β μ a b (fun y => parisiHessian β μ (b,y)) x-parisiHessian β μ (a,x)‖ ≤
      hessianTransportBound β*((b:ℝ)-a) := by
  let P : MomentPolynomial := X 1
  have hP (t : Paper.Overlap) (y : ℝ) : polynomialJetField β μ P t y = parisiHessian β μ (t,y) := by
    simp [P,polynomialJetField,parisiSpatialJet_two]
  rw [compactTransition_of_le β μ hab,←funext (hP b),←conditionalMoment_eq_transition β μ P a b hab,
    ←hP a x,←conditionalMoment_self β hβ μ P a x,conditionalMoment_end_increment β hβ μ P a a b le_rfl hab]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (a:ℝ)) (b := (b:ℝ))
    (C := hessianTransportBound β) (f := fun t => β^2*(
      conditionalMoment β μ (momentDrift0 P) a (kernelLevel t) x+
        parisiCDF μ t*conditionalMoment β μ (momentDrift1 P) a (kernelLevel t) x)) ?_
  · exact h.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b from hab))])
  · intro t _
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg β)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (conditionalMoment_bound β μ (momentDrift0 P) a (kernelLevel t) x) ?_)) (sq_nonneg β)
    rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ t)).trans
      (conditionalMoment_bound β μ (momentDrift1 P) a (kernelLevel t) x)

end
end SKSharp.Scalar
