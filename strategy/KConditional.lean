module
public import KDynkin

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativeFollowup FourPapersCommon Filter
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

def conditionalMoment (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a t : Paper.Overlap) (x : ℝ) : ℝ :=
  ∫ W, polynomialJetField β μ P t (scalarFutureEndpointExtended β μ a t x W)
    ∂canonicalWienerMeasure

def conditionalDerivative (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a t : Paper.Overlap) (x : ℝ) : ℝ :=
  ∫ W, polynomialJetField β μ (polynomialSpatialDerivative P) t
    (scalarFutureEndpointExtended β μ a t x W) * scalarFutureJacobianExtended β μ a t x W
    ∂canonicalWienerMeasure

theorem conditionalMoment_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a t : Paper.Overlap) (x : ℝ) :
    ‖conditionalMoment β μ P a t x‖ ≤ uniformPolynomialMomentBound β P := by
  simpa only [conditionalMoment,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure)
      (.of_forall fun W => norm_polynomialJetField_le_uniform β μ P t (scalarFutureEndpointExtended β μ a t x W))

private theorem jacobianExtended_bound (β : ℝ) (μ : Paper.ParisiMeasure)
    (a t : Paper.Overlap) (x : ℝ) (W : C(Paper.Overlap,ℝ)) :
    ‖scalarFutureJacobianExtended β μ a t x W‖ ≤ Real.exp (β^2) := by
  let u := projIcc (0:ℝ) 1 zero_le_one ((t:ℝ)-a)
  obtain ⟨hp,hle⟩ := scalarRestartFlowJacobian_pos_le β μ a a.property.1 x W u u.property
  change 0 < scalarFutureJacobianExtended β μ a t x W at hp
  rw [Real.norm_of_nonneg hp.le]
  exact hle

private theorem conditionalDerivative_integrand_bound (β : ℝ) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a t : Paper.Overlap) (x : ℝ) (W : C(Paper.Overlap,ℝ)) :
    ‖polynomialJetField β μ (polynomialSpatialDerivative P) t (scalarFutureEndpointExtended β μ a t x W) *
      scalarFutureJacobianExtended β μ a t x W‖ ≤
      uniformPolynomialMomentBound β (polynomialSpatialDerivative P)*Real.exp (β^2) := by
  rw [norm_mul]
  exact mul_le_mul (norm_polynomialJetField_le_uniform β μ _ _ _) (jacobianExtended_bound β μ a t x W)
    (norm_nonneg _) (uniformPolynomialMomentBound_nonneg β _)

theorem conditionalDerivative_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a t : Paper.Overlap) (x : ℝ) :
    ‖conditionalDerivative β μ P a t x‖ ≤
      uniformPolynomialMomentBound β (polynomialSpatialDerivative P)*Real.exp (β^2) := by
  simpa only [conditionalDerivative,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure)
      (.of_forall fun W => conditionalDerivative_integrand_bound β μ P a t x W)

private abbrev ConditionalParameters := Paper.Overlap × Paper.Overlap × ℝ

private theorem continuous_conditionalMoment_integrand (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial) :
    Continuous (fun z : ConditionalParameters × C(Paper.Overlap,ℝ) =>
      polynomialJetField β μ P z.1.2.1 (scalarFutureEndpointExtended β μ z.1.1 z.1.2.1 z.1.2.2 z.2)) := by
  have hc : Continuous (fun z : ConditionalParameters × C(Paper.Overlap,ℝ) =>
      ((μ,(z.1.1,(z.1.2.1,z.1.2.2))),z.2) : _ → ScalarFutureParameters × C(Paper.Overlap,ℝ)) := by fun_prop
  have he : Continuous (fun z : ConditionalParameters × C(Paper.Overlap,ℝ) =>
      scalarFutureEndpointExtended β μ z.1.1 z.1.2.1 z.1.2.2 z.2) := by
    convert! (continuous_scalarFutureEndpointExtended β).comp hc using 1
  have harg : Continuous (fun z : ConditionalParameters × C(Paper.Overlap,ℝ) =>
      ((z.1.2.1 : ℝ), scalarFutureEndpointExtended β μ z.1.1 z.1.2.1 z.1.2.2 z.2)) := by
    exact continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_fst)) |>.prodMk he
  convert! (continuous_polynomialJetField β μ P).comp harg using 1

private theorem continuous_conditionalDerivative_integrand (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (P : MomentPolynomial) :
    Continuous (fun z : ConditionalParameters × C(Paper.Overlap,ℝ) =>
      polynomialJetField β μ (polynomialSpatialDerivative P) z.1.2.1
        (scalarFutureEndpointExtended β μ z.1.1 z.1.2.1 z.1.2.2 z.2) *
        scalarFutureJacobianExtended β μ z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  have hc : Continuous (fun z : ConditionalParameters × C(Paper.Overlap,ℝ) =>
      ((μ,(z.1.1,(z.1.2.1,z.1.2.2))),z.2) : _ → ScalarFutureParameters × C(Paper.Overlap,ℝ)) := by fun_prop
  have hJ : Continuous (fun z : ConditionalParameters × C(Paper.Overlap,ℝ) =>
      scalarFutureJacobianExtended β μ z.1.1 z.1.2.1 z.1.2.2 z.2) := by
    convert! (continuous_scalarFutureJacobianExtended β hβ).comp hc using 1
  exact (continuous_conditionalMoment_integrand β μ (polynomialSpatialDerivative P)).mul hJ

theorem continuous_conditionalMoment (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial) :
    Continuous (fun z : Paper.Overlap × Paper.Overlap × ℝ => conditionalMoment β μ P z.1 z.2.1 z.2.2) := by
  let C := uniformPolynomialMomentBound β P
  have hc := continuous_conditionalMoment_integrand β μ P
  unfold conditionalMoment
  apply continuous_of_dominated (μ := canonicalWienerMeasure) (bound := fun _ => C)
  · intro z
    have harg : Continuous (fun W : C(Paper.Overlap,ℝ) => (z,W)) := continuous_const.prodMk continuous_id
    convert! (hc.comp harg).measurable.aestronglyMeasurable using 1
  · intro z
    exact .of_forall fun W => norm_polynomialJetField_le_uniform β μ P _ _
  · exact integrable_const _
  · apply Filter.Eventually.of_forall
    intro W
    have harg : Continuous (fun z : ConditionalParameters => (z,W)) := continuous_id.prodMk continuous_const
    convert! hc.comp harg using 1

theorem continuous_conditionalDerivative (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (P : MomentPolynomial) :
    Continuous (fun z : Paper.Overlap × Paper.Overlap × ℝ => conditionalDerivative β μ P z.1 z.2.1 z.2.2) := by
  let C := uniformPolynomialMomentBound β (polynomialSpatialDerivative P)*Real.exp (β^2)
  have hc := continuous_conditionalDerivative_integrand β hβ μ P
  unfold conditionalDerivative
  apply continuous_of_dominated (μ := canonicalWienerMeasure) (bound := fun _ => C)
  · intro z
    have harg : Continuous (fun W : C(Paper.Overlap,ℝ) => (z,W)) := continuous_const.prodMk continuous_id
    convert! (hc.comp harg).measurable.aestronglyMeasurable using 1
  · intro z
    exact .of_forall fun W => conditionalDerivative_integrand_bound β μ P z.1 z.2.1 z.2.2 W
  · exact integrable_const _
  · apply Filter.Eventually.of_forall
    intro W
    have harg : Continuous (fun z : ConditionalParameters => (z,W)) := continuous_id.prodMk continuous_const
    convert! hc.comp harg using 1

theorem conditionalMoment_eq_transition (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a t : Paper.Overlap) (hat : a ≤ t) (x : ℝ) :
    conditionalMoment β μ P a t x =
      scalarTransitionExpectation β μ a t hat (polynomialJetField β μ P t) x := by
  simp only [conditionalMoment,scalarTransitionExpectation,scalarFutureEndpointExtended_eq β μ a t hat]

theorem conditionalMoment_eq_canonical (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a t : Paper.Overlap) (hat : a ≤ t) (x : ℝ) :
    conditionalMoment β μ P a t x = scalarDynkinMoment canonicalBrownianMeasure
      (canonicalParisiRestartState β x μ a a.property.1) β μ P a ((t:ℝ)-a) := by
  have hF : Measurable (polynomialJetField β μ P t) :=
    ((continuous_polynomialJetField β μ P).comp (continuous_const.prodMk continuous_id)).measurable
  rw [conditionalMoment_eq_transition β μ P a t hat,
    scalarTransition_eq_canonical β hβ μ a t hat _ hF x]
  simp only [scalarDynkinMoment,scalarDynkinField,add_sub_cancel]

theorem hasDerivAt_conditionalMoment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a t : Paper.Overlap) (hat : a ≤ t) (x : ℝ) :
    HasDerivAt (conditionalMoment β μ P a t) (conditionalDerivative β μ P a t x) x := by
  have htime : (t:ℝ)-a ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hat,by linarith only [t.property.2,a.property.1]⟩
  simp only [funext (conditionalMoment_eq_transition β μ P a t hat),conditionalDerivative,
    scalarFutureEndpointExtended_eq β μ a t hat,scalarFutureJacobianExtended,
    projIcc_of_mem zero_le_one htime]
  exact hasDerivAt_scalarTransitionExpectation β hβ μ a t hat _ _
    (hasDerivAt_polynomialJetField_spatial β μ P t)
    (norm_polynomialJetField_le_uniform β μ P t)
    (norm_polynomialJetField_le_uniform β μ (polynomialSpatialDerivative P) t) x

theorem conditionalMoment_self (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a : Paper.Overlap) (x : ℝ) :
    conditionalMoment β μ P a a x = polynomialJetField β μ P a x := by
  rw [conditionalMoment_eq_canonical β hβ μ P a a le_rfl]
  simp only [sub_self,scalarDynkinMoment,scalarDynkinField,add_zero,Real.toNNReal_zero,
    canonicalParisiRestartState_zero,integral_const,probReal_univ,one_smul]

theorem conditionalDerivative_self (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a : Paper.Overlap) (x : ℝ) :
    conditionalDerivative β μ P a a x = polynomialJetField β μ (polynomialSpatialDerivative P) a x := by
  have hh := hasDerivAt_conditionalMoment β hβ μ P a a le_rfl x
  rw [funext (conditionalMoment_self β hβ μ P a)] at hh
  exact hh.unique (hasDerivAt_polynomialJetField_spatial β μ P a x)

end
end SKSharp.Scalar
