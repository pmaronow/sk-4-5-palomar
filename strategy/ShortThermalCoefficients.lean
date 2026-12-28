module
public import ShortThermalScalarBracket

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup Paper
open FourPapersCommon (measurable_parisiPhysicalSplitState_past)
open scoped NNReal

namespace SKSharp.Thermal
noncomputable section

def coefficientA (β : ℝ) (μ : Paper.ParisiMeasure) (p q : Level) : ℝ :=
  ∫ ω, (scalarPathMagnetization β μ p ω)^2*(1-(scalarPathMagnetization β μ q ω)^2)
    ∂canonicalBrownianMeasure

def coefficientB (β : ℝ) (μ : Paper.ParisiMeasure) (p q : Level) : ℝ :=
  ∫ ω, scalarPathMagnetization β μ p ω * (scalarPathMagnetization β μ q ω)^3 -
    (scalarPathMagnetization β μ p ω)^2*(scalarPathMagnetization β μ q ω)^2
    ∂canonicalBrownianMeasure

def coefficientH (β : ℝ) (μ : Paper.ParisiMeasure) (p q : Level) : ℝ :=
  ∫ ω, scalarPathMagnetization β μ p ω * scalarPathMagnetization β μ q ω *
    parisiHessian β μ (q,scalarField β μ q ω) ∂canonicalBrownianMeasure

def coefficientC (β : ℝ) (μ : Paper.ParisiMeasure) (p q u : Level) : ℝ :=
  ∫ ω, scalarPathMagnetization β μ p ω * scalarPathMagnetization β μ q ω *
    scalarFutureVariance β μ q u (scalarField β μ q ω) -
    (scalarPathMagnetization β μ p ω)^2*(scalarPathMagnetization β μ q ω)^2
    ∂canonicalBrownianMeasure

def coefficientE (β : ℝ) (μ : Paper.ParisiMeasure) (p q u : Level) : ℝ :=
  coefficientC β μ p q u - coefficientB β μ p q

def coefficientD (β : ℝ) (μ : Paper.ParisiMeasure) (p t q : Level) : ℝ :=
  ∫ ω, scalarPathMagnetization β μ p ω * scalarPathMagnetization β μ t ω *
    (scalarPathMagnetization β μ q ω)^2 -
    (scalarPathMagnetization β μ p ω)^2*(scalarPathMagnetization β μ q ω)^2
    ∂canonicalBrownianMeasure

theorem coefficients_balance (D : Trial) (hφ : StrictMono (varianceMap D))
    (β : ℝ) (hβ : β ≠ 0) {p q : Level} (hpq : p ≤ q) :
    let φ := varianceMap D
    let μ := imageProfile D
    coefficientA β μ (φ p) (φ q) - cdf D q * coefficientB β μ (φ p) (φ q) -
      (∫ u in Ioi q, coefficientC β μ (φ p) (φ q) (φ u) ∂freeMeasure D) =
      coefficientH β μ (φ p) (φ q) := by
  intro φ μ
  have he := scalar_twoOrders_balance D hφ β hβ hpq
  unfold coefficientA coefficientB coefficientC coefficientH
  exact he

def signedTripleConstant (β : ℝ) : ℝ :=
  ((1+2*Real.exp (β^2))*Real.exp (β^2)+1)*scalarFieldSquareConstant β

theorem coefficientB_abs_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p q : Level} (hpq : p ≤ q) :
    |coefficientB β μ p q| ≤ signedTripleConstant β*(p:ℝ) := by
  have h := scalarLeadingSignedTriple_price β hβ μ (v := q) hpq (le_refl (a := q))
  have he (x y : ℝ) : x*y*y^2 = x*y^3 := by ring
  simpa only [coefficientB, signedTripleConstant, he] using h

theorem coefficientH_abs_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p q : Level} (hpq : p ≤ q) :
    |coefficientH β μ p q| ≤ 15*Real.exp (β^2)*scalarFieldSquareConstant β*(p:ℝ) := by
  simpa only [coefficientH, mul_assoc] using scalarLeadingHessian_price β hβ μ hpq

theorem coefficientD_abs_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p t q : Level} (hpt : p ≤ t) (htq : t ≤ q) :
    |coefficientD β μ p t q| ≤ signedTripleConstant β*(p:ℝ) :=
  scalarLeadingSignedTriple_price β hβ μ hpt htq

set_option maxHeartbeats 650000 in
theorem coefficientC_eq_moment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    coefficientC β μ p q u =
      ∫ ω, scalarPathMagnetization β μ p ω*scalarPathMagnetization β μ q ω*
          (scalarPathMagnetization β μ u ω)^2 -
        (scalarPathMagnetization β μ p ω)^2*(scalarPathMagnetization β μ q ω)^2
      ∂canonicalBrownianMeasure := by
  let m := scalarPathMagnetization β μ
  let Z := m p * m q
  let V := fun ω => scalarFutureVariance β μ q u (scalarField β μ q ω)
  let f := fun ω => Z ω * V ω
  let g := fun ω => Z ω * (m u ω)^2
  let k := fun ω => (m p ω)^2*(m q ω)^2
  have hM (r : Level) : Measurable (m r) :=
    (scalarPathMagnetization_adapted β hβ μ r).mono (canonicalBrownianFiltration.le _) le_rfl
  have h1 (r : Level) (ω : BrownianSample) : ‖m r ω‖ ≤ 1 := magField_bound β μ r _
  have h2 (r : Level) (ω : BrownianSample) : ‖m r ω^2‖ ≤ 1 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h1 r ω) 2).trans_eq (one_pow _)
  have hZm : Measurable Z := (hM p).mul (hM q)
  have hZb (ω : BrownianSample) : ‖Z ω‖ ≤ 1 := by
    rw [show Z ω = m p ω*m q ω from rfl, norm_mul]
    exact (mul_le_mul (h1 p ω) (h1 q ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hZa : Measurable[canonicalBrownianFiltration (q:ℝ).toNNReal] Z :=
    ((scalarPathMagnetization_adapted β hβ μ p).mono
      (canonicalBrownianFiltration.mono (Real.toNNReal_mono hpq)) le_rfl).mul
        (scalarPathMagnetization_adapted β hβ μ q)
  have hVm : Measurable V := by
    have hXm : Measurable (scalarField β μ q) :=
      (measurable_parisiPhysicalSplitState_past β 0 hβ μ q).mono (canonicalBrownianFiltration.le _) le_rfl
    let arg : BrownianSample → Level × Level × ℝ := fun ω => (q,u,scalarField β μ q ω)
    have hArg : Measurable arg := measurable_const.prodMk (measurable_const.prodMk hXm)
    change Measurable ((fun z : Level × Level × ℝ =>
      SKSharp.Scalar.conditionalMoment β μ (MvPolynomial.X 0^2) z.1 z.2.1 z.2.2) ∘ arg)
    exact (SKSharp.Scalar.continuous_conditionalMoment β μ (MvPolynomial.X 0^2)).measurable.comp hArg
  have hVb (ω : BrownianSample) : ‖V ω‖ ≤ 1 := by
    unfold V
    rw [scalarFutureVariance_eq_transition β μ hqu]
    exact norm_scalarTransitionExpectation_le β μ q u hqu _ 1
      (fun y => by rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _)
        (norm_parisiGradient_le_one β μ _) 2).trans_eq (one_pow _)) _
  have hiMul {f g : BrownianSample → ℝ} (hf : Measurable f) (hg : Measurable g)
      (hfb : ∀ ω, ‖f ω‖ ≤ 1) (hgb : ∀ ω, ‖g ω‖ ≤ 1) :
      Integrable (fun ω => f ω*g ω) canonicalBrownianMeasure :=
    Integrable.of_bound (hf.mul hg).aestronglyMeasurable 1 <| .of_forall fun ω => by
      change ‖f ω*g ω‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_mul (hfb ω) (hgb ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hfi : Integrable f canonicalBrownianMeasure := hiMul hZm hVm hZb hVb
  have hgi : Integrable g canonicalBrownianMeasure := hiMul hZm ((hM u).pow_const 2) hZb (h2 u)
  have hki : Integrable k canonicalBrownianMeasure :=
    hiMul ((hM p).pow_const 2) ((hM q).pow_const 2) (h2 p) (h2 q)
  change (∫ ω, f ω-k ω ∂canonicalBrownianMeasure) = ∫ ω, g ω-k ω ∂canonicalBrownianMeasure
  rw [integral_sub hfi hki, integral_sub hgi hki]
  congr 1
  exact (futureVariance_averaged β hβ μ hqu hZa hZb).symm

theorem coefficientC_abs_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    |coefficientC β μ p q u| ≤ signedTripleConstant β*(p:ℝ) := by
  rw [coefficientC_eq_moment β hβ μ hpq hqu]
  exact scalarLeadingSignedTriple_price β hβ μ hpq hqu

theorem coefficientE_abs_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    |coefficientE β μ p q u| ≤ 2*signedTripleConstant β*(p:ℝ) := by
  unfold coefficientE
  exact ((abs_sub _ _).trans (add_le_add (coefficientC_abs_le β hβ μ hpq hqu)
    (coefficientB_abs_le β hβ μ hpq))).trans_eq (by ring)

theorem coefficientB_increment_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p q : Level} (hpq : p ≤ q) :
    |coefficientB β μ p q| ≤ 4*β^2*((q:ℝ)-p) := by
  have h := scalarB_abs_le_increment (FRSB.martingale_M β hβ μ)
    (scalarMagnetization_abs_le β μ) (show asScalarTime p ≤ asScalarTime q from Real.toNNReal_mono hpq)
  have hd := nativeScalar_increment_le β hβ μ
    (show asScalarTime p ≤ asScalarTime q from Real.toNNReal_mono hpq)
  unfold coefficientB
  simp only [scalarPathMagnetization_eq_native β hβ μ]
  refine h.trans ?_
  have hd' := mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4)
  simpa only [scalarMagnetization, asScalarTime, Real.coe_toNNReal _ q.property.1, Real.coe_toNNReal _ p.property.1,
    mul_assoc] using hd'

theorem coefficientE_eq_increment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p q u : Level} (hqu : q ≤ u) :
    coefficientE β μ p q u =
      ∫ ω, scalarPathMagnetization β μ p ω*scalarPathMagnetization β μ q ω*
        (scalarFutureVariance β μ q u (scalarField β μ q ω)-(scalarPathMagnetization β μ q ω)^2)
      ∂canonicalBrownianMeasure := by
  let m := scalarPathMagnetization β μ
  let Z : BrownianSample → ℝ := m p*m q
  let W : BrownianSample → ℝ := fun ω => (m q ω)^2
  let V := fun ω => scalarFutureVariance β μ q u (scalarField β μ q ω)
  let K := fun ω => (m p ω)^2*W ω
  have hM (r : Level) : Measurable (m r) :=
    (scalarPathMagnetization_adapted β hβ μ r).mono (canonicalBrownianFiltration.le _) le_rfl
  have hMb (r : Level) (ω : BrownianSample) : ‖m r ω‖ ≤ 1 := magField_bound β μ r _
  have hSql (r : Level) (ω : BrownianSample) : ‖(m r ω)^2‖ ≤ 1 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hMb r ω) 2).trans_eq (one_pow _)
  have hZ : Measurable Z := (hM p).mul (hM q)
  have hZb (ω : BrownianSample) : ‖Z ω‖ ≤ 1 := by
    rw [show Z ω = m p ω*m q ω from rfl, norm_mul]
    exact (mul_le_mul (hMb p ω) (hMb q ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hV : Measurable V := by
    let arg : BrownianSample → Level × Level × ℝ := fun ω => (q,u,scalarField β μ q ω)
    have hXm : Measurable (scalarField β μ q) :=
      (measurable_parisiPhysicalSplitState_past β 0 hβ μ q).mono (canonicalBrownianFiltration.le _) le_rfl
    have hArg : Measurable arg := measurable_const.prodMk (measurable_const.prodMk hXm)
    change Measurable ((fun z : Level × Level × ℝ =>
      SKSharp.Scalar.conditionalMoment β μ (MvPolynomial.X 0^2) z.1 z.2.1 z.2.2) ∘ arg)
    exact (SKSharp.Scalar.continuous_conditionalMoment β μ (MvPolynomial.X 0^2)).measurable.comp hArg
  have hiMul {f g : BrownianSample → ℝ} (hf : Measurable f) (hg : Measurable g)
      (hfb : ∀ ω, ‖f ω‖ ≤ 1) (hgb : ∀ ω, ‖g ω‖ ≤ 1) :
      Integrable (fun ω => f ω*g ω) canonicalBrownianMeasure :=
    Integrable.of_bound (hf.mul hg).aestronglyMeasurable 1 <| .of_forall fun ω => by
      change ‖f ω*g ω‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_mul (hfb ω) (hgb ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hKi : Integrable K canonicalBrownianMeasure := hiMul ((hM p).pow_const 2) ((hM q).pow_const 2)
    (hSql p) (hSql q)
  have hVi : Integrable (fun ω => Z ω*V ω) canonicalBrownianMeasure := hiMul hZ hV hZb (fun ω => by
    have hb := scalarFutureVariance_between β μ hqu (scalarField β μ q ω)
    change ‖scalarFutureVariance β μ q u (scalarField β μ q ω)‖ ≤ 1
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2)
  have hWi : Integrable (fun ω => Z ω*W ω) canonicalBrownianMeasure := hiMul hZ ((hM q).pow_const 2)
    hZb (hSql q)
  have he (ω : BrownianSample) : m p ω*(m q ω)^3 = Z ω*W ω := by
    change _ = m p ω*m q ω*(m q ω)^2
    ring
  change (∫ ω, Z ω*V ω-K ω ∂canonicalBrownianMeasure) -
    (∫ ω, m p ω*(m q ω)^3-K ω ∂canonicalBrownianMeasure) =
      ∫ ω, Z ω*(V ω-W ω) ∂canonicalBrownianMeasure
  simp_rw [he, mul_sub]
  rw [integral_sub hVi hKi, integral_sub hWi hKi, integral_sub hVi hWi]
  ring

theorem coefficientE_increment_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p q u : Level} (hqu : q ≤ u) :
    |coefficientE β μ p q u| ≤ β^2*((u:ℝ)-q) := by
  rw [coefficientE_eq_increment β hβ μ hqu]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _ : BrownianSample, β^2*((u:ℝ)-q) ∂canonicalBrownianMeasure :=
      integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _) <|
        .of_forall fun ω => by
          let m := scalarPathMagnetization β μ
          let x := scalarField β μ q ω
          change |m p ω*m q ω*(scalarFutureVariance β μ q u x-(m q ω)^2)| ≤ _
          have h := scalarFutureVariance_bracket β hβ μ hqu x
          have hW : |scalarFutureVariance β μ q u x-(m q ω)^2| ≤ β^2*((u:ℝ)-q) := by
            change |scalarFutureVariance β μ q u x-parisiGradient β μ (q,x)^2| ≤ _
            rw [abs_of_nonneg h.1]; exact h.2
          have hm : |m p ω*m q ω| ≤ 1 := by
            rw [abs_mul]
            exact (mul_le_mul (magField_bound β μ p _) (magField_bound β μ q _)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          rw [abs_mul]
          exact (mul_le_mul hm hW (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

theorem coefficientCommon_increment_le (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    |coefficientC β μ p q u+coefficientE β μ p q u| ≤ 4*β^2*((u:ℝ)-p) := by
  have he : coefficientC β μ p q u+coefficientE β μ p q u =
      coefficientB β μ p q + 2*coefficientE β μ p q u := by unfold coefficientE; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  have hq : 0 ≤ (u:ℝ)-(q:ℝ) := sub_nonneg.mpr hqu
  have hu := add_le_add (coefficientB_increment_le β hβ μ hpq)
    (mul_le_mul_of_nonneg_left (coefficientE_increment_le β hβ μ (p := p) hqu) (by norm_num : (0:ℝ) ≤ 2))
  exact hu.trans (by nlinarith only [mul_nonneg (sq_nonneg β) hq])

end
end SKSharp.Thermal
