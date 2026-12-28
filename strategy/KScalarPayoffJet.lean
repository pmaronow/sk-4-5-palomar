module
public import KFlowTransportBound
public import KTransitionSecond

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

structure BoundedPayoffJet (F : ℝ → ℝ) where
  first : ℝ → ℝ
  second : ℝ → ℝ
  bound : ℝ≥0
  firstBound : ℝ≥0
  secondBound : ℝ≥0
  hasFirst : ∀ x, HasDerivAt F (first x) x
  hasSecond : ∀ x, HasDerivAt first (second x) x
  bounded : ∀ x, ‖F x‖ ≤ bound
  firstBounded : ∀ x, ‖first x‖ ≤ firstBound
  secondBounded : ∀ x, ‖second x‖ ≤ secondBound

namespace BoundedPayoffJet

variable {F G : ℝ → ℝ}

theorem continuous (j : BoundedPayoffJet F) : Continuous F :=
  continuous_iff_continuousAt.mpr fun x => (j.hasFirst x).continuousAt

theorem firstContinuous (j : BoundedPayoffJet F) : Continuous j.first :=
  continuous_iff_continuousAt.mpr fun x => (j.hasSecond x).continuousAt

theorem firstLipschitz (j : BoundedPayoffJet F) : LipschitzWith j.secondBound j.first := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (j.hasSecond x).differentiableAt)
  intro x
  change ‖deriv j.first x‖ ≤ (j.secondBound:ℝ)
  rw [(j.hasSecond x).deriv]
  exact j.secondBounded x

def const (c : ℝ) : BoundedPayoffJet (fun _ => c) where
  first := fun _ => 0
  second := fun _ => 0
  bound := ‖c‖₊
  firstBound := 0
  secondBound := 0
  hasFirst x := hasDerivAt_const x c
  hasSecond x := hasDerivAt_const x 0
  bounded _ := le_rfl
  firstBounded _ := by simp
  secondBounded _ := by simp

def mul (j : BoundedPayoffJet F) (k : BoundedPayoffJet G) : BoundedPayoffJet (F*G) where
  first := fun x => j.first x*G x+F x*k.first x
  second := fun x => j.second x*G x+j.first x*k.first x+(j.first x*k.first x+F x*k.second x)
  bound := j.bound*k.bound
  firstBound := j.firstBound*k.bound+j.bound*k.firstBound
  secondBound := j.secondBound*k.bound+j.firstBound*k.firstBound+(j.firstBound*k.firstBound+j.bound*k.secondBound)
  hasFirst x := (j.hasFirst x).mul (k.hasFirst x)
  hasSecond x := ((j.hasSecond x).mul (k.hasFirst x)).add ((j.hasFirst x).mul (k.hasSecond x))
  bounded x := by
    rw [Pi.mul_apply,norm_mul]
    simp only [NNReal.coe_mul]
    exact mul_le_mul (j.bounded _) (k.bounded _) (norm_nonneg _) (by positivity)
  firstBounded x := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,NNReal.coe_add,NNReal.coe_mul]
    exact add_le_add (mul_le_mul (j.firstBounded _) (k.bounded _) (norm_nonneg _) (by positivity))
      (mul_le_mul (j.bounded _) (k.firstBounded _) (norm_nonneg _) (by positivity))
  secondBounded x := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
    simp only [norm_mul,NNReal.coe_add,NNReal.coe_mul]
    have hjk := mul_le_mul (j.firstBounded x) (k.firstBounded x) (norm_nonneg _) (by positivity)
    exact add_le_add (add_le_add (mul_le_mul (j.secondBounded _) (k.bounded _) (norm_nonneg _) (by positivity)) hjk)
      (add_le_add hjk (mul_le_mul (j.bounded _) (k.secondBounded _) (norm_nonneg _) (by positivity)))

end BoundedPayoffJet

private theorem futureJacobian_bound (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    (x : ℝ) (W : C(Paper.Overlap,ℝ)) : ‖scalarFutureJacobianExtended β μ a b x W‖ ≤ Real.exp (β^2) := by
  let u := projIcc (0:ℝ) 1 zero_le_one ((b:ℝ)-a)
  obtain ⟨hP,h⟩ := scalarRestartFlowJacobian_pos_le β μ a a.property.1 x W u u.property
  change 0 < scalarFutureJacobianExtended β μ a b x W at hP
  rwa [Real.norm_of_nonneg hP.le]

def transitionFieldDerivative (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ W, f (scalarFutureEndpointExtended β μ a b x W)*scalarFutureJacobianExtended β μ a b x W ∂canonicalWienerMeasure

theorem transitionFieldDerivative_bound (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    {f : ℝ → ℝ} {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (x : ℝ) :
    ‖transitionFieldDerivative β μ a b f x‖ ≤ B*Real.exp (β^2) := by
  have hB0 : 0 ≤ B := (norm_nonneg (f 0)).trans (hB 0)
  unfold transitionFieldDerivative
  have h : ∀ W : C(Paper.Overlap,ℝ), ‖f (scalarFutureEndpointExtended β μ a b x W)*
      scalarFutureJacobianExtended β μ a b x W‖ ≤ B*Real.exp (β^2) := by
    intro W
    rw [norm_mul]
    exact mul_le_mul (hB _) (futureJacobian_bound β μ a b x W) (norm_nonneg _) hB0
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (.of_forall h)

set_option maxHeartbeats 550000 in
theorem continuous_transitionFieldDerivative (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) :
    Continuous (fun v : Paper.Overlap×Paper.Overlap×ℝ => transitionFieldDerivative β μ v.1 v.2.1 f v.2.2) := by
  let Z := Paper.Overlap×Paper.Overlap×ℝ
  let g (v : Z) (W : C(Paper.Overlap,ℝ)) :=
    f (scalarFutureEndpointExtended β μ v.1 v.2.1 v.2.2 W)*scalarFutureJacobianExtended β μ v.1 v.2.1 v.2.2 W
  have hc : Continuous (fun p : Z×C(Paper.Overlap,ℝ) => ((μ,p.1),p.2) : _ → ScalarFutureParameters×C(Paper.Overlap,ℝ)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hg : Continuous (Function.uncurry g) := by
    have he : Continuous (fun p : Z×C(Paper.Overlap,ℝ) => scalarFutureEndpointExtended β μ p.1.1 p.1.2.1 p.1.2.2 p.2) := by
      simpa only [Function.comp_def] using (continuous_scalarFutureEndpointExtended β).comp hc
    have hj : Continuous (fun p : Z×C(Paper.Overlap,ℝ) => scalarFutureJacobianExtended β μ p.1.1 p.1.2.1 p.1.2.2 p.2) := by
      simpa only [Function.comp_def] using (continuous_scalarFutureJacobianExtended β hβ).comp hc
    exact (hf.comp he).mul hj
  have hB₀ : 0 ≤ B := (norm_nonneg (f 0)).trans (hB 0)
  apply continuous_of_dominated (μ := canonicalWienerMeasure) (bound := fun _ => B*Real.exp (β^2))
  · intro p
    exact (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro p
    exact .of_forall fun W => by
      change ‖f (scalarFutureEndpointExtended β μ p.1 p.2.1 p.2.2 W)*
        scalarFutureJacobianExtended β μ p.1 p.2.1 p.2.2 W‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hB _) (futureJacobian_bound β μ p.1 p.2.1 p.2.2 W) (norm_nonneg _) hB₀
  · exact integrable_const _
  · exact .of_forall fun W => hg.comp (continuous_id.prodMk continuous_const)

theorem transitionFieldDerivative_ordered (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    (hab : a ≤ b) (f : ℝ → ℝ) (x : ℝ) :
    transitionFieldDerivative β μ a b f x =
      ∫ W, f (parisiPhysicalRestartEndpoint β μ a b hab (x,W))*
        scalarRestartFlowJacobian β μ a a.property.1 x W ((b:ℝ)-a) ∂canonicalWienerMeasure := by
  have h : (b:ℝ)-a ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hab,by linarith only [a.property.1,b.property.2]⟩
  simp only [transitionFieldDerivative,scalarFutureEndpointExtended_eq β μ a b hab,
    scalarFutureJacobianExtended,projIcc_of_mem zero_le_one h]

theorem hasDerivAt_compactTransition (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    (hab : a ≤ b) {f df : ℝ → ℝ} (hF : ∀ x, HasDerivAt f (df x) x)
    {B C : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (hC : ∀ y, ‖df y‖ ≤ C) (x : ℝ) :
    HasDerivAt (compactTransition β μ a b f) (transitionFieldDerivative β μ a b df x) x := by
  rw [funext (compactTransition_of_le β μ hab f),transitionFieldDerivative_ordered β μ a b hab]
  exact hasDerivAt_scalarTransitionExpectation β hβ μ a b hab f df hF hB hC x

theorem transitionFieldDerivative_semigroup (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) {F : ℝ → ℝ} (j : BoundedPayoffJet F) (x : ℝ) :
    transitionFieldDerivative β μ a c j.first x =
      transitionFieldDerivative β μ a b (transitionFieldDerivative β μ b c j.first) x := by
  have ha := hasDerivAt_compactTransition β hβ μ a c (hab.trans hbc) j.hasFirst j.bounded j.firstBounded x
  have hb := hasDerivAt_compactTransition β hβ μ a b hab
    (hasDerivAt_compactTransition β hβ μ b c hbc j.hasFirst j.bounded j.firstBounded)
    (compactTransition_bound β μ b c j.bounded) (transitionFieldDerivative_bound β μ b c j.firstBounded) x
  rw [funext (compactTransition_semigroup β hβ μ a b c hab hbc j.continuous.measurable j.bounded)] at ha
  exact ha.unique hb

theorem transitionFieldDerivative_self (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : Paper.Overlap) {F : ℝ → ℝ} (j : BoundedPayoffJet F) (x : ℝ) :
    transitionFieldDerivative β μ a a j.first x = j.first x := by
  have h := hasDerivAt_compactTransition β hβ μ a a le_rfl j.hasFirst j.bounded j.firstBounded x
  rw [funext (compactTransition_self β hβ μ a j.continuous.measurable)] at h
  exact h.unique (j.hasFirst x)

def BoundedPayoffJet.continuation {F : ℝ → ℝ} (j : BoundedPayoffJet F)
    (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) :
    BoundedPayoffJet (compactTransition β μ a b F) := by
  let c := max a b
  let hac : a ≤ c := le_max_left _ _
  let δ := (c:ℝ)-a
  let Y (x : ℝ) (W : C(Paper.Overlap,ℝ)) := parisiPhysicalRestartEndpoint β μ a c hac (x,W)
  let J (x : ℝ) (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobian β μ a a.property.1 x W δ
  let S (x : ℝ) (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobianSlope β μ a a.property.1 x W δ
  let E := Real.exp (β^2)
  let K := β^2*uniformSpatialConstant β 2*E^2
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (sq_nonneg _) (uniformSpatialConstant_pos β 2).le) (sq_nonneg _)
  have hδ : δ ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hac,by linarith only [a.property.1,c.property.2]⟩
  refine
    { first := transitionFieldDerivative β μ a c j.first
      second := fun x => ∫ W, j.second (Y x W)*(J x W)^2+j.first (Y x W)*S x W ∂canonicalWienerMeasure
      bound := j.bound
      firstBound := j.firstBound*E.toNNReal
      secondBound := j.secondBound*(E.toNNReal)^2+j.firstBound*K.toNNReal
      hasFirst := ?_
      hasSecond := ?_
      bounded := compactTransition_bound β μ a b j.bounded
      firstBounded := ?_
      secondBounded := ?_ }
  · intro x
    have h := hasDerivAt_compactTransition β hβ μ a c hac j.hasFirst j.bounded j.firstBounded x
    have he : compactTransition β μ a b F = compactTransition β μ a c F := by
      unfold compactTransition
      simp only [max_eq_right hac,c]
    rwa [he]
  · intro x
    rw [funext (transitionFieldDerivative_ordered β μ a c hac j.first)]
    exact hasDerivAt_scalarTransitionDerivative β hβ μ a c hac j.first j.second
      j.hasSecond j.firstBounded j.secondBounded x
  · intro x
    simpa only [NNReal.coe_mul,Real.coe_toNNReal E (Real.exp_nonneg (β^2))] using
      transitionFieldDerivative_bound β μ a c j.firstBounded x
  · intro x
    have h (W : C(Paper.Overlap,ℝ)) :
        ‖j.second (Y x W)*(J x W)^2+j.first (Y x W)*S x W‖ ≤ (j.secondBound:ℝ)*E^2+j.firstBound*K := by
      have hJ : ‖J x W‖ ≤ E := by
        obtain ⟨h₀,h₁⟩ := scalarRestartFlowJacobian_pos_le β μ a a.property.1 x W δ hδ
        exact (Real.norm_of_nonneg h₀.le).trans_le h₁
      have hS : ‖S x W‖ ≤ K :=
        (norm_scalarRestartFlowJacobianSlope_le β μ a a.property.1 x W hδ).trans
          (mul_le_of_le_one_right hK hδ.2)
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,norm_pow]
      exact add_le_add
        (mul_le_mul (j.secondBounded _) (pow_le_pow_left₀ (norm_nonneg _) hJ 2) (by positivity) j.secondBound.coe_nonneg)
        (mul_le_mul (j.firstBounded _) hS (norm_nonneg _) j.firstBound.coe_nonneg)
    simpa only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_pow,Real.coe_toNNReal E (Real.exp_nonneg (β^2)),
      Real.coe_toNNReal _ hK,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (.of_forall h)

end
end SKSharp.Scalar
