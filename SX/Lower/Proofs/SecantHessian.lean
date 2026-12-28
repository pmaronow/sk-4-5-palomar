module
public import SX.Lower.Statements.Secant
public import KWindowFlow
public import KWindowKernelEnd
public import KKernelLocalLip
public import KFlowTransportBound
public import KConditionalSemigroup
public import KConditionalSecond
public import KRootProductBound
public import KFlowShort
public import KTransitionSecond
public import ShortThermalJetBV
public import KFlowLipschitz
public import KConditionalEndRates

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon MvPolynomial
open SKSharp.Scalar SKSharp.Thermal
open scoped NNReal Topology

noncomputable section

set_option maxHeartbeats 1000000

private def ls_capFirst (B : ℝ) (R : ℕ → ℝ) (P : MomentPolynomial) : ℝ :=
  jetPrice R (polynomialSpatialDerivative P) * Real.exp (B^2)

private def ls_capSec (B : ℝ) (R : ℕ → ℝ) (P : MomentPolynomial) : ℝ :=
  jetPrice R (polynomialSpatialDerivative (polynomialSpatialDerivative P)) * (Real.exp (B^2))^2 +
    jetPrice R (polynomialSpatialDerivative P) * flowJacobianRate B R

private def ls_capTrans (B : ℝ) (R : ℕ → ℝ) (P : MomentPolynomial) : ℝ :=
  ls_capSec B R P * (B^2 * Real.exp (B^2) * (1 + Real.exp (B^2))) +
    ls_capFirst B R P * flowJacobianRate B R

private def ls_lip (B : ℝ) (R : ℕ → ℝ) (P : MomentPolynomial) : ℝ≥0 :=
  let E : ℝ≥0 := (Real.exp (B^2)).toNNReal
  let J₀ : ℝ≥0 := (flowJacobianRate B R).toNNReal
  let B₁ : ℝ≥0 := (jetPrice R (polynomialSpatialDerivative P)).toNNReal
  let B₂ : ℝ≥0 := (jetPrice R (polynomialSpatialDerivative (polynomialSpatialDerivative P))).toNNReal
  let B₃ : ℝ≥0 := (jetPrice R (polynomialSpatialDerivative
    (polynomialSpatialDerivative (polynomialSpatialDerivative P)))).toNNReal
  (B₃ * E * E^2 + B₂ * (J₀ * E + E * J₀)) + (B₂ * E * J₀ + B₁ * flowJacobianSlopeLip B R)

private theorem ls_jet_lip {θ : ℝ} {R : ℕ → ℝ} (hR : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j)
    (μ : Paper.ParisiMeasure) (S : MomentPolynomial) (t : Paper.Overlap) :
    LipschitzWith (jetPrice R (polynomialSpatialDerivative S)).toNNReal (polynomialJetField θ μ S t) := by
  have hd (x : ℝ) := hasDerivAt_polynomialJetField_spatial θ μ S t x
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  change ‖deriv (polynomialJetField θ μ S t) x‖ ≤
    ((jetPrice R (polynomialSpatialDerivative S)).toNNReal : ℝ)
  rw [(hd x).deriv, Real.coe_toNNReal _ (jetPrice_nonneg _ hR₀)]
  exact hR.field μ (polynomialSpatialDerivative S) t x

private theorem ls_G_bound {θ B : ℝ} {R : ℕ → ℝ} (hB : θ^2 ≤ B^2)
    (hR : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a t : Paper.Overlap) (hat : a ≤ t) (z : ℝ) (W : C(Paper.Overlap,ℝ)) (y : ℝ) :
    ‖polynomialJetField θ μ (polynomialSpatialDerivative (polynomialSpatialDerivative P)) t y *
        (scalarRestartFlowJacobian θ μ a a.property.1 z W ((t:ℝ) - a))^2 +
      polynomialJetField θ μ (polynomialSpatialDerivative P) t y *
        scalarRestartFlowJacobianSlope θ μ a a.property.1 z W ((t:ℝ) - a)‖ ≤ ls_capSec B R P := by
  have hq : (t:ℝ) - a ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (show (a:ℝ) ≤ t from hat), by linarith only [t.property.2, a.property.1]⟩
  have hat1 : (a:ℝ) + ((t:ℝ) - a) ≤ 1 := by linarith only [t.property.2]
  have hJb : ‖scalarRestartFlowJacobian θ μ a a.property.1 z W ((t:ℝ) - a)‖ ≤ Real.exp (B^2) :=
    norm_scalarRestartFlowJacobian_le_common hB μ a z W hq
  have hJ₁ : ‖scalarRestartFlowJacobianSlope θ μ a a.property.1 z W ((t:ℝ) - a)‖ ≤ flowJacobianRate B R :=
    (norm_scalarRestartFlowJacobianSlope_le_common hB hR hR₀ μ a z W hq hat1).trans
      (mul_le_of_le_one_right (flowJacobianRate_nonneg B hR₀) hq.2)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_mul]
  unfold ls_capSec
  exact add_le_add (mul_le_mul (hR.field μ _ t y) (pow_le_pow_left₀ (norm_nonneg _) hJb 2)
      (sq_nonneg _) (jetPrice_nonneg _ hR₀))
    (mul_le_mul (hR.field μ _ t y) hJ₁ (norm_nonneg _) (jetPrice_nonneg _ hR₀))

private theorem ls_cond_cap {θ B : ℝ} {R : ℕ → ℝ} (hB : θ^2 ≤ B^2)
    (hR : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a b : Paper.Overlap) (hab : a ≤ b) (x : ℝ) :
    ‖conditionalSecondDerivative θ μ P a b x‖ ≤ ls_capSec B R P := by
  have hq : (b:ℝ) - a ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (show (a:ℝ) ≤ b from hab), by linarith only [b.property.2, a.property.1]⟩
  simp only [conditionalSecondDerivative, scalarFutureEndpointExtended_eq θ μ a b hab,
    scalarFutureJacobianExtended, projIcc_of_mem zero_le_one hq]
  refine (norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (C := ls_capSec B R P)
    (.of_forall fun W => ls_G_bound hB hR hR₀ μ P a b hab x W
      (parisiPhysicalRestartEndpoint θ μ a b hab (x,W)))).trans_eq ?_
  rw [probReal_univ, mul_one]

private theorem ls_cond_lip {θ B : ℝ} {R : ℕ → ℝ} (hθ : θ ≠ 0) (hB : θ^2 ≤ B^2)
    (hR : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a t : Paper.Overlap) (hat : a ≤ t) :
    LipschitzWith (ls_lip B R P) (conditionalSecondDerivative θ μ P a t) := by
  let q := (t:ℝ) - a
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (show (a:ℝ) ≤ t from hat), by unfold q; linarith only [t.property.2, a.property.1]⟩
  have hat1 : (a:ℝ) + q ≤ 1 := by unfold q; linarith only [t.property.2]
  let Y (W : C(Paper.Overlap,ℝ)) (x : ℝ) := scalarRestartFlow θ μ a a.property.1 x W q
  let J (W : C(Paper.Overlap,ℝ)) (x : ℝ) := scalarRestartFlowJacobian θ μ a a.property.1 x W q
  let J₁ (W : C(Paper.Overlap,ℝ)) (x : ℝ) := scalarRestartFlowJacobianSlope θ μ a a.property.1 x W q
  let G (W : C(Paper.Overlap,ℝ)) (x : ℝ) :=
    polynomialJetField θ μ (polynomialSpatialDerivative (polynomialSpatialDerivative P)) t (Y W x) *
        (J W x)^2 +
      polynomialJetField θ μ (polynomialSpatialDerivative P) t (Y W x) * J₁ W x
  have hY (W : C(Paper.Overlap,ℝ)) : LipschitzWith (Real.exp (B^2)).toNNReal (Y W) :=
    (scalarRestartFlow_initial_lip θ hθ μ a a.property.1 W hq).weaken
      (Real.toNNReal_mono (Real.exp_le_exp.mpr hB))
  have hJ (W : C(Paper.Overlap,ℝ)) : LipschitzWith (flowJacobianRate B R).toNNReal (J W) :=
    scalarRestartFlowJacobian_initial_lip_common hθ hB hR hR₀ μ a W hq hat1
  have hJ₁ (W : C(Paper.Overlap,ℝ)) : LipschitzWith (flowJacobianSlopeLip B R) (J₁ W) :=
    scalarRestartFlowJacobianSlope_initial_lip_common hθ hB hR hR₀ μ a W hq hat1
  have hbJ (W : C(Paper.Overlap,ℝ)) (z : ℝ) : ‖J W z‖ ≤ Real.exp (B^2) :=
    norm_scalarRestartFlowJacobian_le_common hB μ a z W hq
  have hbJ₁ (W : C(Paper.Overlap,ℝ)) (z : ℝ) : ‖J₁ W z‖ ≤ ((flowJacobianRate B R).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ (flowJacobianRate_nonneg B hR₀)]
    exact (norm_scalarRestartFlowJacobianSlope_le_common hB hR hR₀ μ a z W hq hat1).trans
      (mul_le_of_le_one_right (flowJacobianRate_nonneg B hR₀) hq.2)
  have hbJ' (W : C(Paper.Overlap,ℝ)) (z : ℝ) : ‖J W z‖ ≤ ((Real.exp (B^2)).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact hbJ W z
  have hf₂ (W : C(Paper.Overlap,ℝ)) :
      LipschitzWith ((jetPrice R (polynomialSpatialDerivative
          (polynomialSpatialDerivative (polynomialSpatialDerivative P)))).toNNReal * (Real.exp (B^2)).toNNReal)
        (fun z => polynomialJetField θ μ (polynomialSpatialDerivative (polynomialSpatialDerivative P)) t (Y W z)) :=
    (ls_jet_lip hR hR₀ μ (polynomialSpatialDerivative (polynomialSpatialDerivative P)) t).comp (hY W)
  have hf₁ (W : C(Paper.Overlap,ℝ)) :
      LipschitzWith ((jetPrice R (polynomialSpatialDerivative
          (polynomialSpatialDerivative P))).toNNReal * (Real.exp (B^2)).toNNReal)
        (fun z => polynomialJetField θ μ (polynomialSpatialDerivative P) t (Y W z)) :=
    (ls_jet_lip hR hR₀ μ (polynomialSpatialDerivative P) t).comp (hY W)
  have hbF₂ (y : ℝ) : ‖polynomialJetField θ μ (polynomialSpatialDerivative (polynomialSpatialDerivative P)) t y‖
      ≤ ((jetPrice R (polynomialSpatialDerivative (polynomialSpatialDerivative P))).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ (jetPrice_nonneg _ hR₀)]
    exact hR.field μ _ t y
  have hbF₁ (y : ℝ) : ‖polynomialJetField θ μ (polynomialSpatialDerivative P) t y‖
      ≤ ((jetPrice R (polynomialSpatialDerivative P)).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ (jetPrice_nonneg _ hR₀)]
    exact hR.field μ _ t y
  have hbJ₂ (W : C(Paper.Overlap,ℝ)) (z : ℝ) :
      ‖(J W z)^2‖ ≤ (((Real.exp (B^2)).toNNReal ^ 2 : ℝ≥0) : ℝ) := by
    rw [norm_pow, NNReal.coe_pow, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbJ W z) 2
  have hp (W : C(Paper.Overlap,ℝ)) :
      LipschitzWith ((flowJacobianRate B R).toNNReal * (Real.exp (B^2)).toNNReal +
        (Real.exp (B^2)).toNNReal * (flowJacobianRate B R).toNNReal) (fun z => (J W z)^2) := by
    simpa only [pow_two] using lipschitz_product_of_bounds (hJ W) (hJ W) (hbJ' W) (hbJ' W)
  have hLG (W : C(Paper.Overlap,ℝ)) : LipschitzWith (ls_lip B R P) (G W) := by
    have h₁ := lipschitz_product_of_bounds (hf₂ W) (hp W) (fun z => hbF₂ _) (fun z => hbJ₂ W z)
    have h₂ := lipschitz_product_of_bounds (hf₁ W) (hJ₁ W) (fun z => hbF₁ _) (hbJ₁ W)
    exact h₁.add h₂
  have hM (z : ℝ) : Measurable (fun W => G W z) := by
    have harg : Measurable (fun W : C(Paper.Overlap,ℝ) => (W,q)) :=
      measurable_id.prodMk measurable_const
    have hY' : Measurable (fun W => Y W z) := by
      convert! (measurable_uncurry_scalarRestartFlow_noise θ hθ μ a a.property.1 z).comp harg using 1
    have hJm := measurable_scalarRestartFlowJacobian θ hθ μ a a.property.1 z q hq.1
    have hJm₁ := measurable_scalarRestartJacobianSlope θ hθ μ a z hq
    have hpc (S : MomentPolynomial) : Continuous (polynomialJetField θ μ S t) := by
      have ha : Continuous (fun y : ℝ => ((t:ℝ),y)) := continuous_const.prodMk continuous_id
      convert! (continuous_polynomialJetField θ μ S).comp ha using 1
    exact (((hpc (polynomialSpatialDerivative (polynomialSpatialDerivative P))).measurable.comp hY').mul
      (hJm.pow_const 2)).add (((hpc (polynomialSpatialDerivative P)).measurable.comp hY').mul hJm₁)
  have hI (z : ℝ) : Integrable (fun W => G W z) canonicalWienerMeasure :=
    (integrable_const (ls_capSec B R P)).mono' (hM z).aestronglyMeasurable
      (.of_forall fun W => ls_G_bound hB hR hR₀ μ P a t hat z W (Y W z))
  have he (z : ℝ) : conditionalSecondDerivative θ μ P a t z = ∫ W, G W z ∂canonicalWienerMeasure := by
    simp only [conditionalSecondDerivative, scalarFutureEndpointExtended_eq θ μ a t hat,
      scalarPhysicalRestartEndpoint_eq_flow, scalarFutureJacobianExtended,
      projIcc_of_mem zero_le_one hq, G, Y, J, J₁, q]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [he x, he y, dist_eq_norm, ← integral_sub (hI x) (hI y)]
  have hh (W : C(Paper.Overlap,ℝ)) : ‖G W x - G W y‖ ≤ (ls_lip B R P : ℝ) * dist x y := by
    simpa only [dist_eq_norm] using (hLG W).dist_le_mul x y
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (.of_forall hh)

private theorem ls_cond_trans {θ B : ℝ} {R : ℕ → ℝ} (hθ : θ ≠ 0) (hB : θ^2 ≤ B^2)
    (hR : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    ‖compactTransition θ μ a b (conditionalSecondDerivative θ μ P b c) x -
      conditionalSecondDerivative θ μ P a c x‖ ≤ ls_capTrans B R P * ((b:ℝ) - a) := by
  let δ := (b:ℝ) - a
  let Y (W : C(Paper.Overlap,ℝ)) := parisiPhysicalRestartEndpoint θ μ a b hab (x,W)
  let J (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobian θ μ a a.property.1 x W δ
  let J₁ (W : C(Paper.Overlap,ℝ)) := scalarRestartFlowJacobianSlope θ μ a a.property.1 x W δ
  let N := conditionalSecondDerivative θ μ P b c
  let U := conditionalDerivative θ μ P b c
  have hδ : δ ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (show (a:ℝ) ≤ b from hab), by unfold δ; linarith only [b.property.2, a.property.1]⟩
  have hat : (a:ℝ) + δ ≤ 1 := by unfold δ; linarith only [b.property.2]
  have hYm : Measurable Y :=
    (measurable_parisiPhysicalRestartEndpoint θ hθ μ a b hab).comp (measurable_const.prodMk measurable_id)
  have hJm : Measurable J := measurable_scalarRestartFlowJacobian θ hθ μ a a.property.1 x δ hδ.1
  have hJ₁m : Measurable J₁ := measurable_scalarRestartJacobianSlope θ hθ μ a x hδ
  have harg : Continuous (fun y : ℝ => (b,c,y)) := by fun_prop
  have hUm : Measurable U := by
    simpa only [U, Function.comp_def] using ((continuous_conditionalDerivative θ hθ μ P).comp harg).measurable
  have hNm : Measurable N := by
    simpa only [N, Function.comp_def, max_eq_right hbc] using
      ((continuous_conditionalSecondDerivative_ordered θ hθ μ P).comp harg).measurable
  have hUb (y : ℝ) : ‖U y‖ ≤ ls_capFirst B R P := conditionalDerivative_common hR hB μ P b c y
  have hNb (y : ℝ) : ‖N y‖ ≤ ls_capSec B R P := ls_cond_cap hB hR hR₀ μ P b c hbc y
  have hJb (W : C(Paper.Overlap,ℝ)) : ‖J W‖ ≤ Real.exp (B^2) :=
    norm_scalarRestartFlowJacobian_le_common hB μ a x W hδ
  have hJ₁b (W : C(Paper.Overlap,ℝ)) : ‖J₁ W‖ ≤ flowJacobianRate B R * δ :=
    norm_scalarRestartFlowJacobianSlope_le_common hB hR hR₀ μ a x W hδ hat
  have hF (W : C(Paper.Overlap,ℝ)) : ‖flowIncrementFactor θ μ a b x W‖ ≤ B^2 * Real.exp (B^2) :=
    (flowIncrementFactor_bound θ μ a b x W).trans
      (mul_le_mul hB (Real.exp_le_exp.mpr hB) (Real.exp_pos _).le (sq_nonneg _))
  have hJdiff (W : C(Paper.Overlap,ℝ)) :
      ‖1 - (J W)^2‖ ≤ (B^2 * Real.exp (B^2) * (1 + Real.exp (B^2))) * δ := by
    rw [show 1 - (J W)^2 = -(J W - 1) * (1 + J W) by ring, norm_mul, norm_neg,
      show J W - 1 = δ * flowIncrementFactor θ μ a b x W from
        scalarRestartFlowJacobian_sub_eq_incrementFactor θ μ a b hab x W,
      norm_mul, Real.norm_of_nonneg hδ.1]
    have h1 : ‖(1:ℝ) + J W‖ ≤ 1 + Real.exp (B^2) :=
      (norm_add_le _ _).trans (add_le_add (by simp : ‖(1:ℝ)‖ ≤ 1) (hJb W))
    have hk : 0 ≤ δ * (B^2 * Real.exp (B^2)) :=
      mul_nonneg hδ.1 (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hF W) hδ.1) h1 (norm_nonneg _) hk).trans_eq ?_
    ring
  have hSec : 0 ≤ ls_capSec B R P := by
    unfold ls_capSec
    exact add_nonneg (mul_nonneg (jetPrice_nonneg _ hR₀) (sq_nonneg _))
      (mul_nonneg (jetPrice_nonneg _ hR₀) (flowJacobianRate_nonneg B hR₀))
  have hFirst : 0 ≤ ls_capFirst B R P := by
    unfold ls_capFirst
    exact mul_nonneg (jetPrice_nonneg _ hR₀) (Real.exp_pos _).le
  let Rw (W : C(Paper.Overlap,ℝ)) := N (Y W) * (1 - (J W)^2) - U (Y W) * J₁ W
  have hRb (W : C(Paper.Overlap,ℝ)) : ‖Rw W‖ ≤ ls_capTrans B R P * δ := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul]
    refine (add_le_add (mul_le_mul (hNb _) (hJdiff W) (norm_nonneg _) hSec)
      (mul_le_mul (hUb _) (hJ₁b W) (norm_nonneg _) hFirst)).trans_eq ?_
    unfold ls_capTrans
    ring
  have hAi : Integrable (fun W => N (Y W)) canonicalWienerMeasure :=
    (integrable_const (ls_capSec B R P)).mono' (hNm.comp hYm).aestronglyMeasurable
      (.of_forall fun W => hNb (Y W))
  have hRi : Integrable Rw canonicalWienerMeasure :=
    (integrable_const (ls_capTrans B R P * δ)).mono'
      (((hNm.comp hYm).mul (measurable_const.sub (hJm.pow_const 2))).sub
        ((hUm.comp hYm).mul hJ₁m)).aestronglyMeasurable (.of_forall hRb)
  rw [compactTransition_of_le θ μ hab, conditionalSecondDerivative_semigroup θ hθ μ P a b c hab hbc,
    scalarTransitionExpectation]
  have hE (W : C(Paper.Overlap,ℝ)) : N (Y W) * (J W)^2 + U (Y W) * J₁ W = N (Y W) - Rw W := by
    unfold Rw; ring
  change ‖(∫ W, N (Y W) ∂canonicalWienerMeasure) -
    (∫ W, N (Y W) * (J W)^2 + U (Y W) * J₁ W ∂canonicalWienerMeasure)‖ ≤ _
  simp_rw [hE]
  rw [integral_sub hAi hRi, sub_sub_cancel]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (.of_forall hRb)

private theorem ls_hess_trans {θ B : ℝ} {R : ℕ → ℝ} (hθ : θ ≠ 0) (hB : θ^2 ≤ B^2)
    (hR : JetCaps θ R) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) (hab : a ≤ b) (x : ℝ) :
    ‖compactTransition θ μ a b (fun y => parisiHessian θ μ (b,y)) x - parisiHessian θ μ (a,x)‖ ≤
      jetRate B R (X 1) * ((b:ℝ) - a) := by
  let P : MomentPolynomial := X 1
  have hP (t : Paper.Overlap) (y : ℝ) : polynomialJetField θ μ P t y = parisiHessian θ μ (t,y) := by
    simp [P, polynomialJetField, parisiSpatialJet_two]
  have e1 : compactTransition θ μ a b (fun y => parisiHessian θ μ (b,y)) x =
      conditionalMoment θ μ P a b x := by
    rw [compactTransition_of_le θ μ hab, ← funext (hP b), ← conditionalMoment_eq_transition θ μ P a b hab]
  have e2 : parisiHessian θ μ (a,x) = conditionalMoment θ μ P a a x := by
    rw [conditionalMoment_self θ hθ μ P a x, hP a x]
  rw [e1, e2]
  exact JetCaps.increment hθ μ P hR hB le_rfl hab x

private theorem ls_kernel_lip {θ B : ℝ} {R : ℕ → ℝ} (hθ : θ ≠ 0) (hB : θ^2 ≤ B^2)
    (hR : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (μ : Paper.ParisiMeasure)
    (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) :
    ‖kernelHessianResponse θ μ b c - kernelHessianResponse θ μ a c‖ ≤
      ((((14 + ls_lip B R gradientSquare : ℝ≥0)) : ℝ)^2 * (2*θ^2 + 2*θ^4) +
        ls_capSec B R gradientSquare * jetRate B R (X 1) + 1 * ls_capTrans B R gradientSquare) *
        ((b:ℝ) - a) := by
  rw [kernelHessianResponse_eq_root θ hθ μ b c hbc, kernelHessianResponse_eq_root θ hθ μ a c (hab.trans hbc)]
  have hF : LipschitzWith (14 + ls_lip B R gradientSquare) (fun y => parisiHessian θ μ ((b:ℝ),y)) :=
    (lipschitzWith_parisiHessian θ hθ μ b).weaken (le_add_of_nonneg_right zero_le)
  have hG : LipschitzWith (14 + ls_lip B R gradientSquare)
      (conditionalSecondDerivative θ μ gradientSquare b c) :=
    (ls_cond_lip hθ hB hR hR₀ μ gradientSquare b c hbc).weaken (le_add_of_nonneg_left zero_le)
  have hH : Measurable (fun y : ℝ => parisiHessian θ μ ((a:ℝ),y)) :=
    (continuous_parisiHessian_all θ μ).measurable.comp (measurable_const.prodMk measurable_id)
  have hI : Measurable (fun y : ℝ => conditionalSecondDerivative θ μ gradientSquare a c y) := by
    have hc : Continuous (fun y : ℝ => ((a, c, y) : Paper.Overlap × Paper.Overlap × ℝ)) := by fun_prop
    simpa only [Function.comp_def, max_eq_right (hab.trans hbc)] using
      ((continuous_conditionalSecondDerivative_ordered θ hθ μ gradientSquare).comp hc).measurable
  have key := scalarRoot_product_transport_bound θ hθ μ a b hab hF hG hH hI
    (A := 1) (B := ls_capSec B R gradientSquare) (T := jetRate B R (X 1))
    (U := ls_capTrans B R gradientSquare)
    (fun y => norm_parisiHessian_le_one_all θ μ ((b:ℝ),y))
    (fun y => ls_cond_cap hB hR hR₀ μ gradientSquare b c hbc y)
    (fun y => norm_parisiHessian_le_one_all θ μ ((a:ℝ),y))
    (fun y => ls_cond_cap hB hR hR₀ μ gradientSquare a c (hab.trans hbc) y)
    (fun y => ls_hess_trans hθ hB hR μ a b hab y)
    (fun y => ls_cond_trans hθ hB hR hR₀ μ gradientSquare a b c hab hbc y)
  exact key

end

public theorem SecantHessian : SKSharp.Low.SecantHessianStatement := by
  intro β hβ1
  have hβ : 0 < β := by linarith
  obtain ⟨R, hR₀, hR⟩ := windowJetCaps β hβ
  refine ⟨max 0 ((((14 + ls_lip β R gradientSquare : ℝ≥0)) : ℝ)^2 * (2*β^2 + 2*β^4) +
    ls_capSec β R gradientSquare * jetRate β R (X 1) + 1 * ls_capTrans β R gradientSquare), ?_⟩
  unfold SKSharp.Low.SecantHessian
  refine ⟨le_max_left _ _, ?_⟩
  intro d hd μ a b z hab hbz
  have hβ2 : 0 < β^2/2 := by have := pow_pos hβ 2; linarith
  have hd0 : 0 < d := lt_of_lt_of_le hβ2 hd.1
  have hθ : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hθ2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
  have hJ : JetCaps (Real.sqrt d) R := hR _ hθ (by rw [hθ2]; exact hd)
  have hB : (Real.sqrt d)^2 ≤ β^2 := by rw [hθ2]; exact hd.2
  have key := ls_kernel_lip hθ.ne' hB hJ hR₀ μ a b z hab hbz
  have h4 : (Real.sqrt d)^4 ≤ β^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) (add_nonneg (sq_nonneg β) (sq_nonneg (Real.sqrt d)))]
  have hC : ((((14 + ls_lip β R gradientSquare : ℝ≥0)) : ℝ)^2 * (2*(Real.sqrt d)^2 + 2*(Real.sqrt d)^4) +
        ls_capSec β R gradientSquare * jetRate β R (X 1) + 1 * ls_capTrans β R gradientSquare) ≤
      ((((14 + ls_lip β R gradientSquare : ℝ≥0)) : ℝ)^2 * (2*β^2 + 2*β^4) +
        ls_capSec β R gradientSquare * jetRate β R (X 1) + 1 * ls_capTrans β R gradientSquare) := by
    have hm := mul_le_mul_of_nonneg_left
      (show 2*(Real.sqrt d)^2 + 2*(Real.sqrt d)^4 ≤ 2*β^2 + 2*β^4 by linarith only [hB, h4])
      (sq_nonneg (((14 + ls_lip β R gradientSquare : ℝ≥0)) : ℝ))
    linarith only [hm]
  have hba : 0 ≤ (b:ℝ) - a := sub_nonneg.mpr hab
  rw [← Real.norm_eq_abs]
  refine key.trans ?_
  exact mul_le_mul_of_nonneg_right (hC.trans (le_max_right _ _)) hba

end SKSharp.Lower.Proofs
