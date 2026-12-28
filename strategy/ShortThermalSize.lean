module
public import ShortThermalParity
public import ShortThermalScalarGap
public import QuantitativeFollowup.ScalarFiniteMarkedDensity
public import FourPapersCommon.L2CauchySchwarz

@[expose] public section

open MeasureTheory Set Paper FRSB FourPapersCommon QuantitativeFollowup
open scoped NNReal ENNReal
open SKSharp.Scalar

namespace SKSharp.Thermal
noncomputable section

abbrev scalarField (β : ℝ) (μ : Paper.ParisiMeasure) (p : Paper.Overlap) :=
  parisiPhysicalSplitState β 0 μ p

def scalarPathMagnetization (β : ℝ) (μ : Paper.ParisiMeasure) (p : Paper.Overlap)
    (ω : Paper.BrownianSample) : ℝ := parisiGradient β μ (p, scalarField β μ p ω)

theorem scalarField_eq_optimalStateReal (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (p : Paper.Overlap) (ω : Paper.BrownianSample) :
    scalarField β μ p ω = optimalStateReal β μ ω p := by
  unfold scalarField
  rw [parisiPhysicalSplitState_eq_selected β hβ, optimalStateReal_eq_selected β hβ μ]
  have he := selectedParisiItoState_eq β 0 hβ μ (t := (p : ℝ).toNNReal)
    (by rw [Real.coe_toNNReal _ p.property.1]; exact p.property.2) ω
  rwa [Real.coe_toNNReal _ p.property.1] at he

def scalarFieldSquareConstant (β : ℝ) : ℝ := Real.sqrt (8*(3*β^4+β^8))

theorem scalarField_secondMoment (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (p : Paper.Overlap) :
    Integrable (fun ω => (scalarField β μ p ω)^2) canonicalBrownianMeasure ∧
      (∫ ω, (scalarField β μ p ω)^2 ∂canonicalBrownianMeasure) ≤
        scalarFieldSquareConstant β*(p : ℝ) := by
  let f := fun ω => (scalarField β μ p ω)^2
  have h := optimalState_fourthMoment β hβ μ p.property
  have hm : Measurable f := ((measurable_parisiPhysicalSplitState_past β 0 hβ μ p).mono
    (canonicalBrownianFiltration.le _) le_rfl).pow_const 2
  have hF : Integrable (fun ω => (f ω)^2) canonicalBrownianMeasure := by
    simpa only [f, ← pow_mul, Nat.reduceMul, scalarField_eq_optimalStateReal β hβ μ p] using h.1
  have hlp : MemLp f 2 canonicalBrownianMeasure := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    exact hF
  refine ⟨hlp.integrable (by norm_num), ?_⟩
  have h1 : MemLp (fun _ : Paper.BrownianSample => (1 : ℝ)) 2 canonicalBrownianMeasure :=
    memLp_const _
  have hc := integral_mul_abs_le_sqrt_product f _ hlp h1
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul] at hc
  refine (le_abs_self _).trans (hc.trans ?_)
  change Real.sqrt (∫ ω, (f ω)^2 ∂canonicalBrownianMeasure) ≤ _
  rw [show scalarFieldSquareConstant β*(p:ℝ) = Real.sqrt (8*(3*β^4+β^8)*(p:ℝ)^2) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq p.property.1]
    rfl]
  apply Real.sqrt_le_sqrt
  simpa only [f, ← pow_mul, Nat.reduceMul, scalarField_eq_optimalStateReal β hβ μ p] using h.2

theorem magField_bound (β : ℝ) (μ : Paper.ParisiMeasure) (p : Paper.Overlap) (x : ℝ) :
    ‖parisiGradient β μ (p,x)‖ ≤ 1 := norm_parisiGradient_le_one β μ _

theorem magField_le_abs (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (p : Paper.Overlap) (x : ℝ) : |parisiGradient β μ (p,x)| ≤ |x| := by
  have h := (lipschitzWith_parisiGradient_all β μ p).dist_le_mul x 0
  rwa [Real.dist_eq, parisiGradient_at_zero β hβ μ p p.property, sub_zero, Real.dist_eq,
    sub_zero, NNReal.coe_one, one_mul] at h

theorem scalarPathMagnetization_adapted (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (p : Paper.Overlap) :
    Measurable[canonicalBrownianFiltration (p:ℝ).toNNReal] (scalarPathMagnetization β μ p) :=
  (lipschitzWith_parisiGradient_all β μ p).continuous.measurable.comp
    (measurable_parisiPhysicalSplitState_past β 0 hβ μ p)

theorem scalarLeadingOdd_price (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) {p q : Paper.Overlap} (hpq : p ≤ q)
    {F : ℝ → ℝ} {L : ℝ≥0} (hf : Function.Odd F) (hF : LipschitzWith L F)
    {C : ℝ} (hb : ∀ x, ‖F x‖ ≤ C) :
    |∫ ω, scalarPathMagnetization β μ p ω * F (scalarField β μ q ω)
      ∂canonicalBrownianMeasure| ≤
        L * Real.exp (β^2) * scalarFieldSquareConstant β*(p : ℝ) := by
  let Fp := scalarTransitionExpectation β μ p q hpq F
  let K := (L : ℝ) * Real.exp (β^2)
  have hK : 0 ≤ K := by positivity
  have ho : Function.Odd Fp := scalarTransition_odd β hβ μ p q hpq hF.continuous.measurable hf
  have hl := scalarTransition_lipschitz β hβ μ p q hpq hF hb
  have h0 : Fp 0 = 0 := ho.map_zero
  have hFb (x : ℝ) : |Fp x| ≤ K*|x| := by
    have he := hl.dist_le_mul x 0
    change dist (Fp x) (Fp 0) ≤ _ at he
    rwa [h0, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, NNReal.coe_mul,
      Real.coe_toNNReal _ (Real.exp_pos _).le] at he
  have hM := scalarPathMagnetization_adapted β hβ μ p
  have hw := scalarTransition_weighted_expectation β 0 hβ μ p q hpq F hF.continuous.measurable
    C hb (scalarPathMagnetization β μ p) hM 1 (fun ω => magField_bound β μ p _)
  rw [hw]
  have hq2 := scalarField_secondMoment β hβ μ p
  have hbound (ω : Paper.BrownianSample) :
      |scalarPathMagnetization β μ p ω * Fp (scalarField β μ p ω)| ≤
        K * (scalarField β μ p ω)^2 := by
    rw [abs_mul]
    refine (mul_le_mul (magField_le_abs β hβ μ p _) (hFb _) (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
    rw [mul_left_comm, ← sq_abs, pow_two]
  exact abs_integral_le_integral_abs.trans <| ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (hq2.1.const_mul K) (.of_forall hbound)).trans_eq
    (integral_const_mul _ _)).trans ((mul_le_mul_of_nonneg_left hq2.2 hK).trans_eq (by unfold K; ring))

theorem scalarLeadingSquare_price (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (p q : Paper.Overlap) :
    |∫ ω, (scalarPathMagnetization β μ p ω)^2 * (scalarPathMagnetization β μ q ω)^2
      ∂canonicalBrownianMeasure| ≤ scalarFieldSquareConstant β*(p : ℝ) := by
  have hq2 := scalarField_secondMoment β hβ μ p
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) hq2.1 (.of_forall fun ω => ?_)).trans hq2.2)
  change |(scalarPathMagnetization β μ p ω)^2 * (scalarPathMagnetization β μ q ω)^2| ≤
    (scalarField β μ p ω)^2
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hmq : (scalarPathMagnetization β μ q ω)^2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (magField_bound β μ q _) 2).trans_eq (one_pow _)
  exact (mul_le_of_le_one_right (sq_nonneg _) hmq).trans (by
    rw [← sq_abs (scalarPathMagnetization β μ p ω), ← sq_abs (scalarField β μ p ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (magField_le_abs β hβ μ p _) 2)

theorem scalarLeadingTriple_price (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) {p q u : Paper.Overlap} (hpq : p ≤ q) (hqu : q ≤ u) :
    |∫ ω, scalarPathMagnetization β μ p ω * scalarPathMagnetization β μ q ω *
        (scalarPathMagnetization β μ u ω)^2 ∂canonicalBrownianMeasure| ≤
      (1+2*Real.exp (β^2))*Real.exp (β^2)*scalarFieldSquareConstant β*(p : ℝ) := by
  let F := fun x => parisiGradient β μ (u,x)^2
  have hF : LipschitzWith 2 F := by
    simpa only [F, pow_two, mul_one, one_mul, show (1 : ℝ≥0)+1 = 2 by norm_num] using
      lipschitz_product_of_bounds (A := 1) (B := 1) (lipschitzWith_parisiGradient_all β μ u)
      (lipschitzWith_parisiGradient_all β μ u) (magField_bound β μ u) (magField_bound β μ u)
  have hFE : Function.Even F := by intro x; simp only [F, parisiGradient_odd β hβ μ _ _ u.property, neg_sq]
  have hFB (x : ℝ) : ‖F x‖ ≤ 1 := by
    unfold F
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (magField_bound β μ u x) 2).trans_eq (one_pow _)
  let G := scalarTransitionExpectation β μ q u hqu F
  have hGE := scalarTransition_even β hβ μ q u hqu hF.continuous.measurable hFE
  have hGL := scalarTransition_lipschitz β hβ μ q u hqu hF hFB
  have hGB := norm_scalarTransitionExpectation_le β μ q u hqu F 1 hFB
  let J := fun x => parisiGradient β μ (q,x) * G x
  have hJL := lipschitz_product_of_bounds (A := 1) (B := 1) (lipschitzWith_parisiGradient_all β μ q)
    hGL (magField_bound β μ q) hGB
  have hJO : Function.Odd J := by
    intro x
    have he : G (-x) = G x := hGE x
    simp only [J, he, parisiGradient_odd β hβ μ _ _ q.property, neg_mul]
  have hJB (x : ℝ) : ‖J x‖ ≤ 1 := by
    unfold J
    rw [norm_mul]
    exact (mul_le_mul (magField_bound β μ q _) (hGB x) (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hP := (scalarPathMagnetization_adapted β hβ μ p).mono
    (canonicalBrownianFiltration.mono (Real.toNNReal_mono hpq)) le_rfl
  have hQ := scalarPathMagnetization_adapted β hβ μ q
  let Z := fun ω => scalarPathMagnetization β μ p ω * scalarPathMagnetization β μ q ω
  have hZB (ω : Paper.BrownianSample) : ‖Z ω‖ ≤ 1 := by
    unfold Z
    rw [norm_mul]
    exact (mul_le_mul (magField_bound β μ p _) (magField_bound β μ q _)
      (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hW := scalarTransition_weighted_expectation β 0 hβ μ q u hqu F hF.continuous.measurable
    1 hFB Z (hP.mul hQ) 1 hZB
  change |∫ ω, Z ω * F (scalarField β μ u ω) ∂canonicalBrownianMeasure| ≤ _
  rw [hW]
  have he : (∫ ω, Z ω * G (scalarField β μ q ω) ∂canonicalBrownianMeasure) =
      ∫ ω, scalarPathMagnetization β μ p ω * J (scalarField β μ q ω)
        ∂canonicalBrownianMeasure := by
    apply integral_congr_ae
    filter_upwards with ω
    change scalarPathMagnetization β μ p ω * scalarPathMagnetization β μ q ω *
      G (scalarField β μ q ω) = scalarPathMagnetization β μ p ω *
        (scalarPathMagnetization β μ q ω * G (scalarField β μ q ω))
    exact mul_assoc _ _ _
  change |∫ ω, Z ω * G (scalarField β μ q ω) ∂canonicalBrownianMeasure| ≤ _
  rw [he]
  convert scalarLeadingOdd_price β hβ μ hpq hJO hJL hJB using 2
  simp [Real.coe_toNNReal _ (Real.exp_pos _).le]

theorem scalarHessian_even (β : ℝ) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) : Function.Even (fun x => parisiHessian β μ (q,x)) := by
  intro x
  have he (z : ℝ) :
      iteratedDeriv 2 (fun y => parisiPotential β μ (q,y)) z = parisiHessian β μ (q,z) := by
    rw [show (2:ℕ) = 1+1 by norm_num, iteratedDeriv_parisiPotential_eq_gradient β μ 1 q z q.property,
      iteratedDeriv_one, (hasDerivAt_parisiGradient_spatial_all β μ q z).deriv]
  have h := parisiPotential_iteratedDeriv_parity β μ q q.property 2 x
  simpa only [he, neg_sq, one_pow, one_mul] using h

theorem scalarLeadingHessian_price (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) {p q : Paper.Overlap} (hpq : p ≤ q) :
    |∫ ω, scalarPathMagnetization β μ p ω * (scalarPathMagnetization β μ q ω *
        parisiHessian β μ (q,scalarField β μ q ω)) ∂canonicalBrownianMeasure| ≤
      15*Real.exp (β^2)*scalarFieldSquareConstant β*(p : ℝ) := by
  let F := fun x => parisiGradient β μ (q,x) * parisiHessian β μ (q,x)
  have hF : LipschitzWith 15 F := by
    simpa only [F, mul_one, one_mul, show (1 : ℝ≥0)+14 = 15 by norm_num] using
      lipschitz_product_of_bounds (A := 1) (B := 1) (lipschitzWith_parisiGradient_all β μ q)
        (lipschitzWith_parisiHessian β hβ μ q) (magField_bound β μ q)
        (fun x => norm_parisiHessian_le_one_all β μ (q,x))
  have ho : Function.Odd F := by
    intro x
    have he : parisiHessian β μ (q,-x) = parisiHessian β μ (q,x) :=
      scalarHessian_even β μ q x
    simp only [F, he, parisiGradient_odd β hβ μ _ _ q.property, neg_mul]
  have hb (x : ℝ) : ‖F x‖ ≤ 1 := by
    unfold F
    rw [norm_mul]
    exact (mul_le_mul (magField_bound β μ q _) (norm_parisiHessian_le_one_all β μ _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [NNReal.coe_ofNat, F, scalarPathMagnetization] using
    scalarLeadingOdd_price β hβ μ hpq ho hF hb

theorem scalarLeadingSignedTriple_price (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) {p t u v : Paper.Overlap} (hpt : p ≤ t) (htu : t ≤ u) :
    |∫ ω, scalarPathMagnetization β μ p ω * scalarPathMagnetization β μ t ω *
        (scalarPathMagnetization β μ u ω)^2 -
        (scalarPathMagnetization β μ p ω)^2 * (scalarPathMagnetization β μ v ω)^2
      ∂canonicalBrownianMeasure| ≤
      ((1+2*Real.exp (β^2))*Real.exp (β^2)+1)*scalarFieldSquareConstant β*(p : ℝ) := by
  let m := scalarPathMagnetization β μ
  have hm (s : Paper.Overlap) : Measurable (m s) :=
    (scalarPathMagnetization_adapted β hβ μ s).mono (canonicalBrownianFiltration.le _) le_rfl
  have hmb (s : Paper.Overlap) (ω : Paper.BrownianSample) : ‖m s ω‖ ≤ 1 :=
    magField_bound β μ s _
  let f := fun ω => m p ω*m t ω*(m u ω)^2
  let g := fun ω => (m p ω)^2*(m v ω)^2
  have hfi : Integrable f canonicalBrownianMeasure := by
    apply Integrable.of_bound (((hm p).mul (hm t)).mul ((hm u).pow_const 2)).aestronglyMeasurable 1
    filter_upwards with ω
    change ‖m p ω * m t ω * (m u ω)^2‖ ≤ 1
    simp only [norm_mul, norm_pow]
    refine (mul_le_mul (mul_le_mul (hmb p ω) (hmb t ω) (norm_nonneg _) zero_le_one)
      (pow_le_pow_left₀ (norm_nonneg _) (hmb u ω) 2) (sq_nonneg _) (by norm_num)).trans_eq ?_
    norm_num
  have hgi : Integrable g canonicalBrownianMeasure := by
    apply Integrable.of_bound (((hm p).pow_const 2).mul ((hm v).pow_const 2)).aestronglyMeasurable 1
    filter_upwards with ω
    change ‖(m p ω)^2 * (m v ω)^2‖ ≤ 1
    simp only [norm_mul, norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hmb p ω) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hmb v ω) 2) (sq_nonneg _) (by norm_num)).trans_eq ?_
    norm_num
  change |∫ ω, f ω - g ω ∂canonicalBrownianMeasure| ≤ _
  rw [integral_sub hfi hgi]
  exact ((abs_sub _ _).trans (add_le_add (scalarLeadingTriple_price β hβ μ hpt htu)
    (scalarLeadingSquare_price β hβ μ p v))).trans_eq (by ring)

end
end SKSharp.Thermal
