module
public import KTransitionSecond
public import KFlowLipschitz

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def conditionalSecondDerivative (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a t : Paper.Overlap) (x : ℝ) : ℝ :=
  ∫ W, polynomialJetField β μ (polynomialSpatialDerivative (polynomialSpatialDerivative P)) t
      (scalarFutureEndpointExtended β μ a t x W)*(scalarFutureJacobianExtended β μ a t x W)^2 +
    polynomialJetField β μ (polynomialSpatialDerivative P) t
      (scalarFutureEndpointExtended β μ a t x W) *
    scalarRestartFlowJacobianSlope β μ a a.property.1 x W (projIcc 0 1 zero_le_one ((t:ℝ)-a))
    ∂canonicalWienerMeasure

theorem hasDerivAt_conditionalDerivative (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P : MomentPolynomial) (a t : Paper.Overlap) (hat : a ≤ t) (x : ℝ) :
    HasDerivAt (conditionalDerivative β μ P a t) (conditionalSecondDerivative β μ P a t x) x := by
  have hq : (t:ℝ)-a ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (show (a:ℝ) ≤ t from hat),by linarith only [t.property.2,a.property.1]⟩
  unfold conditionalDerivative conditionalSecondDerivative
  simp only [scalarFutureEndpointExtended_eq β μ a t hat,scalarFutureJacobianExtended,
    projIcc_of_mem zero_le_one hq]
  exact hasDerivAt_scalarTransitionDerivative β hβ μ a t hat _ _
    (hasDerivAt_polynomialJetField_spatial β μ (polynomialSpatialDerivative P) t)
    (norm_polynomialJetField_le_uniform β μ (polynomialSpatialDerivative P) t)
    (norm_polynomialJetField_le_uniform β μ (polynomialSpatialDerivative (polynomialSpatialDerivative P)) t) x

private theorem polynomialJetField_lip (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial) (t : ℝ) :
    LipschitzWith (uniformPolynomialMomentBound β (polynomialSpatialDerivative P)).toNNReal
      (polynomialJetField β μ P t) := by
  have hd (x : ℝ) := hasDerivAt_polynomialJetField_spatial β μ P t x
  apply lipschitzWith_of_nnnorm_deriv_le fun x => (hd x).differentiableAt
  intro x
  change ‖deriv (polynomialJetField β μ P t) x‖ ≤
    ((uniformPolynomialMomentBound β (polynomialSpatialDerivative P)).toNNReal:ℝ)
  rw [(hd x).deriv,Real.coe_toNNReal _ (uniformPolynomialMomentBound_nonneg _ _)]
  exact norm_polynomialJetField_le_uniform β μ _ _ _

theorem conditionalSecondDerivative_lip (β : ℝ) (hβ : β ≠ 0) (P : MomentPolynomial) :
    ∃ L : ℝ≥0, ∀ (μ : Paper.ParisiMeasure) (a t : Paper.Overlap), a ≤ t →
      LipschitzWith L (conditionalSecondDerivative β μ P a t) := by
  let E := (Real.exp (β^2)).toNNReal
  let J₀ := (β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2).toNNReal
  let Q := polynomialSpatialDerivative P
  let R := polynomialSpatialDerivative Q
  let B₁ := (uniformPolynomialMomentBound β Q).toNNReal
  let B₂ := (uniformPolynomialMomentBound β R).toNNReal
  let B₃ := (uniformPolynomialMomentBound β (polynomialSpatialDerivative R)).toNNReal
  obtain ⟨J₂,hJ₂⟩ := scalarRestartFlowJacobianSlope_initial_lip β hβ
  let L := (B₃*E*E^2+B₂*(J₀*E+E*J₀))+(B₂*E*J₀+B₁*J₂)
  refine ⟨L,?_⟩
  intro μ a t hat
  let q := (t:ℝ)-a
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (show (a:ℝ) ≤ t from hat),by unfold q; linarith only [t.property.2,a.property.1]⟩
  let Y (W : C(Paper.Overlap,ℝ)) (x : ℝ) := scalarRestartFlow β μ a a.property.1 x W q
  let J (W : C(Paper.Overlap,ℝ)) (x : ℝ) := scalarRestartFlowJacobian β μ a a.property.1 x W q
  let J₁ (W : C(Paper.Overlap,ℝ)) (x : ℝ) := scalarRestartFlowJacobianSlope β μ a a.property.1 x W q
  let G (W : C(Paper.Overlap,ℝ)) (x : ℝ) :=
    polynomialJetField β μ R t (Y W x)*(J W x)^2+polynomialJetField β μ Q t (Y W x)*J₁ W x
  have hY (W : C(Paper.Overlap,ℝ)) : LipschitzWith E (Y W) :=
    scalarRestartFlow_initial_lip β hβ μ a a.property.1 W hq
  have hJ (W : C(Paper.Overlap,ℝ)) : LipschitzWith J₀ (J W) :=
    scalarRestartFlowJacobian_initial_lip β hβ μ a a.property.1 W hq
  have hbJ (W : C(Paper.Overlap,ℝ)) (z : ℝ) : ‖J W z‖ ≤ E := by
    obtain ⟨h₀,h₁⟩ := scalarRestartFlowJacobian_pos_le β μ a a.property.1 z W q hq
    change 0 < J W z at h₀
    rwa [Real.norm_of_nonneg h₀.le,show (E:ℝ) = Real.exp (β^2) from Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hbJ₁ (W : C(Paper.Overlap,ℝ)) (z : ℝ) : ‖J₁ W z‖ ≤ J₀ := by
    have h₀ : 0 ≤ β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (uniformSpatialConstant_pos _ _).le) (sq_nonneg _)
    rw [show (J₀:ℝ) = _ from Real.coe_toNNReal _ h₀]
    exact (norm_scalarRestartFlowJacobianSlope_le β μ a a.property.1 z W hq).trans
      (mul_le_of_le_one_right h₀ hq.2)
  have hbF₁ (y : ℝ) : ‖polynomialJetField β μ Q t y‖ ≤ B₁ := by
    rw [show (B₁:ℝ) = _ from Real.coe_toNNReal _ (uniformPolynomialMomentBound_nonneg β Q)]
    exact norm_polynomialJetField_le_uniform β μ _ _ _
  have hbF₂ (y : ℝ) : ‖polynomialJetField β μ R t y‖ ≤ B₂ := by
    rw [show (B₂:ℝ) = _ from Real.coe_toNNReal _ (uniformPolynomialMomentBound_nonneg β R)]
    exact norm_polynomialJetField_le_uniform β μ _ _ _
  have hLG (W : C(Paper.Overlap,ℝ)) : LipschitzWith L (G W) := by
    have hf₁ : LipschitzWith (B₂*E) (fun z => polynomialJetField β μ Q t (Y W z)) :=
      (polynomialJetField_lip β μ Q t).comp (hY W)
    have hf₂ : LipschitzWith (B₃*E) (fun z => polynomialJetField β μ R t (Y W z)) :=
      (polynomialJetField_lip β μ R t).comp (hY W)
    have hp : LipschitzWith (J₀*E+E*J₀) (fun z => (J W z)^2) := by
      simpa only [pow_two] using lipschitz_product_of_bounds (hJ W) (hJ W) (hbJ W) (hbJ W)
    have hbJ₂ (z : ℝ) : ‖(J W z)^2‖ ≤ (E^2:ℝ≥0) := by
      rw [norm_pow,NNReal.coe_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbJ W z) _
    exact (lipschitz_product_of_bounds hf₂ hp (fun z => hbF₂ _) hbJ₂).add
      (lipschitz_product_of_bounds hf₁ (hJ₂ μ a a.property.1 W hq) (fun z => hbF₁ _) (hbJ₁ W))
  have hM (z : ℝ) : Measurable (fun W => G W z) := by
    have harg : Measurable (fun W : C(Paper.Overlap,ℝ) => (W,q)) := measurable_id.prodMk measurable_const
    have hY : Measurable (fun W => Y W z) := by
      convert! (measurable_uncurry_scalarRestartFlow_noise β hβ μ a a.property.1 z).comp harg using 1
    have hJm := measurable_scalarRestartFlowJacobian β hβ μ a a.property.1 z q hq.1
    have hJm₁ := measurable_scalarRestartJacobianSlope β hβ μ a z hq
    have hp (S : MomentPolynomial) : Continuous (polynomialJetField β μ S t) := by
      have ha : Continuous (fun y : ℝ => ((t:ℝ),y)) := continuous_const.prodMk continuous_id
      convert! (continuous_polynomialJetField β μ S).comp ha using 1
    exact (((hp R).measurable.comp hY).mul (hJm.pow_const 2)).add
      (((hp Q).measurable.comp hY).mul hJm₁)
  have hI (z : ℝ) : Integrable (fun W => G W z) canonicalWienerMeasure := by
    refine (integrable_const ((B₂*E^2+B₁*J₀:ℝ≥0):ℝ)).mono' (hM z).aestronglyMeasurable (.of_forall fun W => ?_)
    dsimp only [G]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow,norm_mul,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_pow]
    exact add_le_add (mul_le_mul (hbF₂ _) (pow_le_pow_left₀ (norm_nonneg _) (hbJ W z) _) (by positivity) B₂.coe_nonneg)
      (mul_le_mul (hbF₁ _) (hbJ₁ W z) (norm_nonneg _) B₁.coe_nonneg)
  have he (z : ℝ) : conditionalSecondDerivative β μ P a t z = ∫ W, G W z ∂canonicalWienerMeasure := by
    simp only [conditionalSecondDerivative,scalarFutureEndpointExtended_eq β μ a t hat,
      scalarPhysicalRestartEndpoint_eq_flow,scalarFutureJacobianExtended,projIcc_of_mem zero_le_one hq,G,Y,J,J₁,Q,R,q]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [he x,he y,dist_eq_norm,←integral_sub (hI x) (hI y)]
  have hh (W : C(Paper.Overlap,ℝ)) : ‖G W x-G W y‖ ≤ (L:ℝ)*dist x y := by
    simpa only [dist_eq_norm (G W x) (G W y)] using (hLG W).dist_le_mul x y
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (.of_forall hh)

private theorem field_diffQuotient_bound {f df : ℝ → ℝ} {L : ℝ≥0}
    (hd : ∀ x, HasDerivAt f (df x) x) (hL : LipschitzWith L df)
    (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    dist ((f (x+δ)-f x)/δ) (df x) ≤ L*δ := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f df
    (show x < x+δ by linarith only [hδ]) hcont.continuousOn (fun t _ => hd t)
  have h : df z = (f (x+δ)-f x)/δ := by simpa only [add_sub_cancel_left] using hz'
  rw [←h]
  exact (hL.dist_le_mul z x).trans (mul_le_mul_of_nonneg_left (by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
    linarith only [hz.2]) L.coe_nonneg)

theorem continuous_conditionalSecondDerivative_ordered (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (P : MomentPolynomial) :
    Continuous (fun z : Paper.Overlap×Paper.Overlap×ℝ =>
      conditionalSecondDerivative β μ P z.1 (max z.1 z.2.1) z.2.2) := by
  obtain ⟨L,hL⟩ := conditionalSecondDerivative_lip β hβ P
  let A := Paper.Overlap×Paper.Overlap×ℝ
  let f (n : ℕ) (z : A) :=
    (conditionalDerivative β μ P z.1 (max z.1 z.2.1) (z.2.2+1/((n:ℝ)+1))-
      conditionalDerivative β μ P z.1 (max z.1 z.2.1) z.2.2)/(1/((n:ℝ)+1))
  let g (z : A) := conditionalSecondDerivative β μ P z.1 (max z.1 z.2.1) z.2.2
  have hc (n : ℕ) : Continuous (f n) := by
    have h₀ : Continuous (fun z : A => conditionalDerivative β μ P z.1 (max z.1 z.2.1) z.2.2) := by
      convert! (continuous_conditionalDerivative β hβ μ P).comp
        (show Continuous (fun z : A => (z.1,max z.1 z.2.1,z.2.2)) by fun_prop) using 1
    have h₁ : Continuous (fun z : A => conditionalDerivative β μ P z.1 (max z.1 z.2.1)
        (z.2.2+1/((n:ℝ)+1))) := by
      convert! (continuous_conditionalDerivative β hβ μ P).comp
        (show Continuous (fun z : A => (z.1,max z.1 z.2.1,z.2.2+1/((n:ℝ)+1))) by fun_prop) using 1
    exact (h₁.sub h₀).div_const _
  have hu : TendstoUniformly f g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (L:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
      have hh : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
      simpa only [one_div,mul_zero] using hh.const_mul (L:ℝ)
    filter_upwards [hlim.eventually_lt_const hε] with n hn z
    have hn₀ : 0 < 1/((n:ℝ)+1) := by positivity
    have hd (x : ℝ) := hasDerivAt_conditionalDerivative β hβ μ P z.1 (max z.1 z.2.1) (le_max_left _ _) x
    exact dist_comm (f n z) (g z) ▸
      (field_diffQuotient_bound hd (hL μ z.1 (max z.1 z.2.1) (le_max_left _ _)) z.2.2 hn₀).trans_lt hn
  exact hu.continuous (.of_forall hc)

end
end SKSharp.Scalar
