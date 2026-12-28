module
public import SX.Short.Statements.MovingKernel
public import KWindowFlow
public import KWindowKernelArea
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
public import WeakClock

namespace SKSharp.Short.Proofs

private theorem speed_window (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ0 : 0 ≤ D.ρ)
    (hρ1 : D.ρ ≤ 1/2) :
    D.β^2/2 ≤ SKUpper.scalarSpeed D ∧ SKUpper.scalarSpeed D ≤ D.β^2 := by
  have hN' : (2:ℝ) ≤ (D.N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < D.N := by linarith
  have hNne : (D.N:ℝ) ≠ 0 := hNpos.ne'
  have hq0 : 0 ≤ (1 - D.ρ)/(D.N:ℝ) := div_nonneg (by linarith) hNpos.le
  have hq1 : (1 - D.ρ)/(D.N:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hNpos]
    nlinarith
  have key : SKUpper.scalarSpeed D = D.β^2 * (1 - (1 - D.ρ)/(D.N:ℝ)) := by
    unfold SKUpper.scalarSpeed SKUpper.fieldSpeed SKUpper.incidentVariance SKUpper.oldTime
    field_simp
    ring
  have hb : 0 ≤ D.β^2 := sq_nonneg _
  rw [key]
  constructor
  · nlinarith
  · nlinarith

private theorem blend_abs_le_one (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ0 : 0 ≤ D.ρ)
    (hρ1 : D.ρ ≤ 1/2) :
    |SKSharp.blend D| ≤ 1 := by
  obtain ⟨hl, _⟩ := speed_window D hN hρ0 hρ1
  have hβsq : 0 < D.β^2 := by
    have := D.positiveBeta
    positivity
  have hpos : 0 < SKUpper.scalarSpeed D := by linarith
  have hN' : (2:ℝ) ≤ (D.N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < D.N := by linarith
  have hinc : 0 ≤ SKUpper.incidentVariance D := by
    unfold SKUpper.incidentVariance SKUpper.oldTime
    exact div_nonneg (mul_nonneg (mul_nonneg hβsq.le (by linarith)) (by linarith)) hNpos.le
  have hfs : 0 ≤ SKUpper.fieldSpeed D.β D.ρ := by
    unfold SKUpper.fieldSpeed
    exact mul_nonneg hβsq.le hρ0
  have hle : SKUpper.incidentVariance D ≤ SKUpper.scalarSpeed D := by
    unfold SKUpper.scalarSpeed
    linarith
  unfold SKSharp.blend
  rw [abs_of_nonneg (div_nonneg hinc hpos.le), div_le_one hpos]
  exact hle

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

private noncomputable def lsConst (β H : ℝ) (R : ℕ → ℝ) : ℝ :=
  β^4*H + β^6/2*(kernelSampleCap β R gradientSquare*kernelSampleRate β R hessianSquare +
    kernelSampleCap β R gradientSquare*kernelSampleCap β R hessianSquare)

private noncomputable def leConst (β : ℝ) (R : ℕ → ℝ) : ℝ :=
  β^4*kernelSampleRate β R hessianSquare +
    β^6/2*(kernelSampleCap β R gradientSquare*kernelSampleRate β R hessianSquare)

private theorem lsConst_nonneg {β H : ℝ} {R : ℕ → ℝ} (hR₀ : ∀ j, 0 ≤ R j) (hH : 0 ≤ H) :
    0 ≤ lsConst β H R := by
  unfold lsConst
  have h4 : 0 ≤ β^4 := by positivity
  have h6 : 0 ≤ β^6/2 := by positivity
  have hc := kernelSampleCap_nonneg β hR₀ gradientSquare
  have hr := kernelSampleRate_nonneg β hR₀ hessianSquare
  have hc2 := kernelSampleCap_nonneg β hR₀ hessianSquare
  exact add_nonneg (mul_nonneg h4 hH)
    (mul_nonneg h6 (add_nonneg (mul_nonneg hc hr) (mul_nonneg hc hc2)))

private theorem leConst_nonneg {β : ℝ} {R : ℕ → ℝ} (hR₀ : ∀ j, 0 ≤ R j) :
    0 ≤ leConst β R := by
  unfold leConst
  have h4 : 0 ≤ β^4 := by positivity
  have h6 : 0 ≤ β^6/2 := by positivity
  have hc := kernelSampleCap_nonneg β hR₀ gradientSquare
  have hr := kernelSampleRate_nonneg β hR₀ hessianSquare
  exact add_nonneg (mul_nonneg h4 hr) (mul_nonneg h6 (mul_nonneg hc hr))

private theorem abs_combine {p q P Q X Y x0 y0 : ℝ} (hp : 0 ≤ p) (hpP : p ≤ P)
    (hq : 0 ≤ q) (hqQ : q ≤ Q) (hX : |X| ≤ x0) (hY : |Y| ≤ y0) :
    |p*X + q*Y| ≤ P*x0 + Q*y0 :=
  (abs_add_le _ _).trans (add_le_add
    (by
      rw [abs_mul, abs_of_nonneg hp]
      exact mul_le_mul hpP hX (abs_nonneg _) (hp.trans hpP))
    (by
      rw [abs_mul, abs_of_nonneg hq]
      exact mul_le_mul hqQ hY (abs_nonneg _) (hq.trans hqQ)))

private theorem startSlope_eq (θ : ℝ) (μ : Paper.ParisiMeasure) {x c : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    covarianceKernelStartSlope θ μ (x,c) = θ^4*kernelHessianResponse θ μ x c +
      θ^6/2*kernelSlopeArea θ μ gradientSquare hessianSquare x c := by
  have hk : ((kernelLevel x : Paper.Overlap) : ℝ) = x :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hx)
  unfold covarianceKernelStartSlope kernelSlopeArea
  dsimp only
  rw [hk]

private theorem endSlope_eq (θ : ℝ) (μ : Paper.ParisiMeasure) {z c : ℝ}
    (hz : z ∈ Icc (0:ℝ) 1) :
    covarianceKernelEndSlope θ μ (z,c) = θ^4*kernelSampleMagnetization θ μ hessianSquare z c +
      θ^6/2*kernelSlopeArea θ μ hessianSquare gradientSquare z c := by
  have hk : ((kernelLevel z : Paper.Overlap) : ℝ) = z :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hI : (∫ l in (0:ℝ)..z, parisiCDF μ l * kernelSampleProduct θ μ gradientSquare hessianSquare l z c)
      = ∫ l in (0:ℝ)..z, parisiCDF μ l * kernelSampleProduct θ μ hessianSquare gradientSquare l c z := by
    apply intervalIntegral.integral_congr
    intro l _
    dsimp only
    rw [kernelSampleProduct_symm]
  unfold covarianceKernelEndSlope kernelSlopeArea
  dsimp only
  rw [hk, hI]

private theorem magnetization_lip {θ B : ℝ} {R : ℕ → ℝ} (hθ : θ ≠ 0) (hB : θ^2 ≤ B^2)
    (hR : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (μ : Paper.ParisiMeasure) (z b c : ℝ) :
    ‖kernelSampleMagnetization θ μ hessianSquare z c - kernelSampleMagnetization θ μ hessianSquare z b‖ ≤
      kernelSampleRate B R hessianSquare * |c - b| := by
  have hK := kernelSampleRate_nonneg B hR₀ hessianSquare
  have hfa : ∀ ω : Paper.BrownianSample, ‖M θ μ (kernelLevel z) ω‖ ≤ 1 := by
    intro ω
    rw [M, jetProcess, parisiSpatialJet_one]
    exact norm_parisiGradient_le_one θ μ _
  have hf : Measurable (M θ μ (kernelLevel z)) :=
    measurable_jetProcess_succ θ hθ μ 0 (kernelLevel z).property
  have hi : ∀ t : ℝ, Integrable
      (fun ω => M θ μ (kernelLevel z) ω * kernelSample θ μ hessianSquare z t ω)
      canonicalBrownianMeasure := by
    intro t
    refine (integrable_const (kernelSampleCap B R hessianSquare)).mono'
      (hf.mul (measurable_kernelSample θ hθ μ hessianSquare z t)).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [norm_mul]
    exact (mul_le_mul (hfa ω) (kernelSample_cap_common hB hR μ hessianSquare z t ω)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hp : ∀ ω : Paper.BrownianSample,
      ‖M θ μ (kernelLevel z) ω * kernelSample θ μ hessianSquare z c ω -
        M θ μ (kernelLevel z) ω * kernelSample θ μ hessianSquare z b ω‖ ≤
        kernelSampleRate B R hessianSquare * |c - b| := by
    intro ω
    have h := (kernelSample_end_lip_common hθ hB hR hR₀ μ hessianSquare z ω).dist_le_mul c b
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hK] at h
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul (hfa ω) h (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  unfold kernelSampleMagnetization productExpectation
  rw [← integral_sub (hi c) (hi b)]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalBrownianMeasure)
      (C := kernelSampleRate B R hessianSquare * |c - b|) (.of_forall hp)

private theorem start_bound {θ β H : ℝ} {R : ℕ → ℝ} (hθ0 : 0 < θ) (hθB : θ^2 ≤ β^2)
    (hθβ : θ ≤ β) (hJ : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (μ : Paper.ParisiMeasure)
    {x y w : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x ≤ y)
    (hH : |kernelHessianResponse θ μ y w - kernelHessianResponse θ μ x w| ≤ H*(y-x)) :
    |covarianceKernelStartSlope θ μ (y,w) - covarianceKernelStartSlope θ μ (x,w)| ≤
      lsConst β H R * (y-x) := by
  have hθ : θ ≠ 0 := hθ0.ne'
  have hθ0' : 0 ≤ θ := hθ0.le
  have hsplit : covarianceKernelStartSlope θ μ (y,w) - covarianceKernelStartSlope θ μ (x,w) =
      θ^4*(kernelHessianResponse θ μ y w - kernelHessianResponse θ μ x w) +
      θ^6/2*(kernelSlopeArea θ μ gradientSquare hessianSquare y w -
        kernelSlopeArea θ μ gradientSquare hessianSquare x w) := by
    rw [startSlope_eq θ μ hy, startSlope_eq θ μ hx]
    ring
  have hA := kernelSlopeArea_start_common (c := w) hθ hθB hJ hR₀ μ gradientSquare hessianSquare
    hx.1 hxy hy.2
  rw [Real.norm_eq_abs] at hA
  rw [hsplit]
  have key := abs_combine (p := θ^4) (q := θ^6/2) (P := β^4) (Q := β^6/2)
    (by positivity) (by gcongr) (by positivity) (by gcongr) hH hA
  unfold lsConst
  refine key.trans_eq ?_
  ring

private theorem end_bound {θ β : ℝ} {R : ℕ → ℝ} (hθ0 : 0 < θ) (hθB : θ^2 ≤ β^2)
    (hθβ : θ ≤ β) (hJ : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (μ : Paper.ParisiMeasure)
    {w x y : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    |covarianceKernelEndSlope θ μ (w,y) - covarianceKernelEndSlope θ μ (w,x)| ≤
      leConst β R * |y-x| := by
  have hθ : θ ≠ 0 := hθ0.ne'
  have hsplit : covarianceKernelEndSlope θ μ (w,y) - covarianceKernelEndSlope θ μ (w,x) =
      θ^4*(kernelSampleMagnetization θ μ hessianSquare w y -
        kernelSampleMagnetization θ μ hessianSquare w x) +
      θ^6/2*(kernelSlopeArea θ μ hessianSquare gradientSquare w y -
        kernelSlopeArea θ μ hessianSquare gradientSquare w x) := by
    rw [endSlope_eq θ μ hw, endSlope_eq θ μ hw]
    ring
  have hM := magnetization_lip (B := β) hθ hθB hJ hR₀ μ w x y
  have hA := kernelSlopeArea_end_common (b := x) (c := y) hθ hθB hJ hR₀ μ hessianSquare
    gradientSquare hw
  rw [Real.norm_eq_abs] at hM hA
  rw [hsplit]
  have key := abs_combine (p := θ^4) (q := θ^6/2) (P := β^4) (Q := β^6/2)
    (by positivity) (by gcongr) (by positivity) (by gcongr) hM hA
  unfold leConst
  refine key.trans_eq ?_
  ring

private theorem rem_start (θ : ℝ) (μ : Paper.ParisiMeasure) {x y w : ℝ} (hxy : x ≤ y)
    (hyw : y ≤ w) :
    movingKernelRemainder θ μ x y w =
      covarianceKernelStartSlope θ μ (y,w) - covarianceKernelStartSlope θ μ (x,w) := by
  have hn : w ∉ Ico x y := fun h => (not_lt.mpr hyw) h.2
  have hyw' : y ≤ w := hyw
  unfold movingKernelRemainder movingKernelSlope
  simp only [hyw', (hxy.trans hyw), ↓reduceIte]
  rw [indicator_of_notMem hn, add_zero]

private theorem rem_end (θ : ℝ) (μ : Paper.ParisiMeasure) {x y w : ℝ} (hxy : x ≤ y)
    (hwx : w < x) :
    movingKernelRemainder θ μ x y w =
      covarianceKernelEndSlope θ μ (w,y) - covarianceKernelEndSlope θ μ (w,x) := by
  have hn : w ∉ Ico x y := fun h => (not_le.mpr hwx) h.1
  have hy : ¬ y ≤ w := not_le.mpr (hwx.trans_le hxy)
  have hx : ¬ x ≤ w := not_le.mpr hwx
  unfold movingKernelRemainder movingKernelSlope
  simp only [hy, hx, ↓reduceIte]
  rw [indicator_of_notMem hn, add_zero]

private theorem rem_mid (θ : ℝ) (μ : Paper.ParisiMeasure) {x y w : ℝ} (hxw : x ≤ w)
    (hwy : w < y) :
    movingKernelRemainder θ μ x y w =
      (covarianceKernelEndSlope θ μ (w,y) - covarianceKernelEndSlope θ μ (w,w)) +
        (covarianceKernelStartSlope θ μ (w,w) - covarianceKernelStartSlope θ μ (x,w)) := by
  have hy : ¬ y ≤ w := not_le.mpr hwy
  have hm : w ∈ Ico x y := ⟨hxw, hwy⟩
  unfold movingKernelRemainder movingKernelSlope
  simp only [hy, hxw, ↓reduceIte]
  rw [indicator_of_mem hm]
  unfold movingKernelStep
  ring

private theorem smooth_remainder {β H : ℝ} {R : ℕ → ℝ} {θ : ℝ} (hθ0 : 0 < θ)
    (hθB : θ^2 ≤ β^2) (hθβ : θ ≤ β) (hJ : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (hH : 0 ≤ H)
    (μ : Paper.ParisiMeasure)
    (hHs : ∀ p q r : Paper.Overlap, p ≤ q → q ≤ r →
      |kernelHessianResponse θ μ q r - kernelHessianResponse θ μ p r| ≤ H*((q:ℝ)-p))
    (a b z : Paper.Overlap) (hab : a ≤ b) :
    |movingKernelRemainder θ μ a b z| ≤ (lsConst β H R + leConst β R) * ((b:ℝ)-a) := by
  have hab' : (a:ℝ) ≤ b := hab
  have hba : 0 ≤ (b:ℝ) - a := sub_nonneg.mpr hab'
  have hLs := lsConst_nonneg (β := β) hR₀ hH
  have hLe := leConst_nonneg (β := β) hR₀
  rcases le_or_gt (b:ℝ) (z:ℝ) with h1 | h1
  · rw [rem_start θ μ hab' h1]
    have h := start_bound hθ0 hθB hθβ hJ hR₀ μ a.property b.property hab' (hHs a b z hab h1)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hba)
  · rcases le_or_gt (a:ℝ) (z:ℝ) with h2 | h2
    · rw [rem_mid θ μ h2 h1]
      have e := end_bound hθ0 hθB hθβ hJ hR₀ μ z.property (x := (z:ℝ)) (y := (b:ℝ))
      have s := start_bound hθ0 hθB hθβ hJ hR₀ μ a.property z.property h2
        (hHs a z z h2 le_rfl)
      have hzb : |(b:ℝ) - z| = (b:ℝ) - z := abs_of_nonneg (sub_nonneg.mpr h1.le)
      rw [hzb] at e
      have hsum := (abs_add_le _ _).trans (add_le_add e s)
      refine hsum.trans ?_
      nlinarith [mul_nonneg hLs (sub_nonneg.mpr h1.le), mul_nonneg hLe (sub_nonneg.mpr h2)]
    · rw [rem_end θ μ hab' h2]
      have e := end_bound hθ0 hθB hθβ hJ hR₀ μ z.property (x := (a:ℝ)) (y := (b:ℝ))
      rw [abs_of_nonneg hba] at e
      exact e.trans (mul_le_mul_of_nonneg_right (by linarith) hba)

public theorem MovingKernelRegularity : SKSharp.MovingKernelRegularityStatement := by
  intro s
  have hβ1 : 1 < s.β := s.beta
  have hβ : 0 < s.β := by linarith
  obtain ⟨R, hR₀, hR⟩ := windowJetCaps s.β hβ
  let H : ℝ := max 0 ((((14 + ls_lip s.β R gradientSquare : ℝ≥0)) : ℝ)^2 * (2*s.β^2 + 2*s.β^4) +
    ls_capSec s.β R gradientSquare * jetRate s.β R (X 1) + 1 * ls_capTrans s.β R gradientSquare)
  have hH0 : 0 ≤ H := le_max_left _ _
  refine ⟨lsConst s.β H R + leConst s.β R, add_nonneg (lsConst_nonneg hR₀ hH0) (leConst_nonneg hR₀), ?_⟩
  intro n x a b hab y
  have hN : x.D.N = n := x.time.1
  have hβD : x.D.β = s.β := x.time.2.1
  have hρD : x.D.ρ = x.ρ := x.time.2.2.1
  have hN2 : 2 ≤ x.D.N := by rw [hN]; exact x.size
  have hρ0 : 0 ≤ x.D.ρ := x.D.timeRange.1
  have hρ1 : x.D.ρ ≤ 1/2 := by rw [hρD]; exact x.ht
  obtain ⟨hl, hu⟩ := speed_window x.D hN2 hρ0 hρ1
  rw [hβD] at hl hu
  have hd : SKUpper.scalarSpeed x.D ∈ Set.Icc (s.β^2/2) (s.β^2) := ⟨hl, hu⟩
  have hd0 : 0 < SKUpper.scalarSpeed x.D := lt_of_lt_of_le (by have := pow_pos hβ 2; linarith) hl
  have hθ : 0 < Real.sqrt (SKUpper.scalarSpeed x.D) := Real.sqrt_pos.mpr hd0
  have hθ2 : Real.sqrt (SKUpper.scalarSpeed x.D) ^ 2 = SKUpper.scalarSpeed x.D := Real.sq_sqrt hd0.le
  have hJ : JetCaps (Real.sqrt (SKUpper.scalarSpeed x.D)) R := hR _ hθ (by rw [hθ2]; exact hd)
  have hB : (Real.sqrt (SKUpper.scalarSpeed x.D))^2 ≤ s.β^2 := by rw [hθ2]; exact hd.2
  have hθβ : Real.sqrt (SKUpper.scalarSpeed x.D) ≤ s.β := by
    nlinarith [Real.sqrt_nonneg (SKUpper.scalarSpeed x.D)]
  have hHs : ∀ p q r : Paper.Overlap, p ≤ q → q ≤ r →
      |kernelHessianResponse (Real.sqrt (SKUpper.scalarSpeed x.D)) (SKUpper.imageProfile x.D) q r -
        kernelHessianResponse (Real.sqrt (SKUpper.scalarSpeed x.D)) (SKUpper.imageProfile x.D) p r|
        ≤ H*((q:ℝ)-p) := by
    intro p q r hpq hqr
    have key := ls_kernel_lip hθ.ne' hB hJ hR₀ (SKUpper.imageProfile x.D) p q r hpq hqr
    have h4 : (Real.sqrt (SKUpper.scalarSpeed x.D))^4 ≤ s.β^4 := by
      nlinarith [pow_le_pow_left₀ (sq_nonneg (Real.sqrt (SKUpper.scalarSpeed x.D))) hB 2]
    have hK : ((((14 + ls_lip s.β R gradientSquare : ℝ≥0)) : ℝ)^2 *
        (2*(Real.sqrt (SKUpper.scalarSpeed x.D))^2 + 2*(Real.sqrt (SKUpper.scalarSpeed x.D))^4) +
        ls_capSec s.β R gradientSquare * jetRate s.β R (X 1) + 1 * ls_capTrans s.β R gradientSquare)
        ≤ H := by
      have hm := mul_le_mul_of_nonneg_left
        (show 2*(Real.sqrt (SKUpper.scalarSpeed x.D))^2 + 2*(Real.sqrt (SKUpper.scalarSpeed x.D))^4 ≤
          2*s.β^2 + 2*s.β^4 by linarith only [hB, h4])
        (sq_nonneg (((14 + ls_lip s.β R gradientSquare : ℝ≥0)) : ℝ))
      exact le_trans (by linarith only [hm]) (le_max_right _ _)
    rw [← Real.norm_eq_abs]
    refine key.trans ?_
    exact mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hpq)
  have hVab : SKUpper.varianceMap x.D a ≤ SKUpper.varianceMap x.D b :=
    (SKSharp.Heat.CompactRow.trialVarianceClock_properties x.D
      (SKSharp.WeakClock.of_upper x.geometry.2.1)).2.1.monotone hab
  have key := smooth_remainder hθ hB hθβ hJ hR₀ hH0 (SKUpper.imageProfile x.D) hHs
    (SKUpper.varianceMap x.D a) (SKUpper.varianceMap x.D b) (SKUpper.varianceMap x.D y) hVab
  have hbl := blend_abs_le_one x.D hN2 hρ0 hρ1
  unfold SKSharp.UpperFlank.trialSlopeRemainder
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hbl (abs_nonneg _)).trans ?_
  rw [one_mul]
  exact key

end SKSharp.Short.Proofs
