module
public import SKUpper.MarkedAdapters.SourceRetainedHeatV3
import SKUpper.MarkedAdapters.FiniteProfileCovarianceAtCutV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import FourPapersCommon.GenericFiniteStateCascadeGeneratorMean
import FourPapersCommon.FiniteStateCascadeUniformHessian
import FourPapersCommon.FiniteCascadeTreeFeatureLaw
import FourPapersCommon.FiniteProductInterchange
import OverlapPaper.ReplicaSourceSiteBaselineStep

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper
open scoped NNReal Topology BigOperators ContDiff

namespace SKUpper.Marked

private theorem norm_derivWithin_unit_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f y - f x| ≤ C * |y - x|)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖derivWithin f (Icc (0 : ℝ) 1) x‖ ≤ C := by
  by_cases hd : DifferentiableWithinAt ℝ f (Icc (0 : ℝ) 1) x
  · have : (𝓝[Icc (0 : ℝ) 1 \ {x}] x).NeBot :=
      accPt_principal_iff_nhdsWithin.mp (uniqueDiffOn_Icc zero_lt_one x hx).accPt
    apply le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).norm
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.norm_eq_abs, slope_def_field, abs_div]
    have hxy : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr (fun he => hy.2 (by simp [he])))
    exact (div_le_iff₀ hxy).mpr (h x hx y hy.1)
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd, norm_zero]
    exact hC

private theorem gaussian_step_abs_sub_le {S I : Type} [Fintype S] [Fintype I]
    (a : ℝ) (ha : |a| ≤ 1)
    (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (F : FiniteStateField S → ℝ) (hF : ContDiff ℝ 2 F) (hLip : LipschitzWith 1 F)
    (hB : ∀ H, ‖fderiv ℝ (fderiv ℝ F) H‖ ≤ 1) (H : FiniteStateField S) :
    |finiteStateGaussianStep a L F H - F H| ≤ (Fintype.card I : ℝ) * ‖L‖ ^ 2 := by
  let g (v : ℝ) := finiteStateGaussianStep a (Real.sqrt v • L) F H
  let C := (Fintype.card I : ℝ) * ‖L‖ ^ 2
  have hg : Continuous g :=
    continuous_finiteStateGaussianStep_family a (fun _ : ℝ => F)
      (hF.continuous.comp continuous_snd) 1 (fun _ => hLip)
      (fun v => Real.sqrt v • L) (Real.continuous_sqrt.smul continuous_const)
      (fun _ => H) continuous_const
  have h₁ : ∀ X, ‖fderiv ℝ F X‖ ≤ (1 : ℝ≥0) :=
    fun _ => norm_fderiv_le_of_lipschitz ℝ hLip
  have h₂ : ∀ X, ‖fderiv ℝ (fderiv ℝ F) X‖ ≤ (1 : ℝ≥0) := by
    simpa only [NNReal.coe_one] using hB
  have hgen (v : ℝ) : ‖finiteStateGaussianVarianceGenerator a v L F H‖ ≤ C := by
    rw [finiteStateGaussianVarianceGenerator_eq_stepMean a v L F hF 1 1 h₁ h₂ H]
    let := isProbabilityMeasure_finiteStateGaussianStepLaw a (Real.sqrt v • L) F
      hF.continuous.measurable H (integrable_exp_finiteStateGaussian_lipschitz F hLip _ H a)
    have hb (X : FiniteStateField S) : ‖finiteStateGaussianGeneratorField a L F X‖ ≤ C := by
      rw [Real.norm_eq_abs]
      apply (abs_finiteStateGaussianGeneratorField_le a L F 1 1 h₁ h₂ X).trans
      simp only [finiteStateGaussianGeneratorBound_coe, NNReal.coe_one]
      have hm : 0 ≤ (Fintype.card I : ℝ) * ‖L‖ ^ 2 := by positivity
      dsimp only [C]
      nlinarith [mul_le_mul_of_nonneg_right ha hm]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := finiteStateGaussianStepLaw a (Real.sqrt v • L) F H)
        (Filter.Eventually.of_forall hb)
  let f (v : ℝ) := g (-v)
  have hf : Continuous f := hg.comp continuous_neg
  have hd (v : ℝ) (hv : v ∈ Ico (-1 : ℝ) 0) :
      HasDerivWithinAt f (-finiteStateGaussianVarianceGenerator a (-v) L F H) (Ici v) v := by
    have hd := hasDerivAt_finiteStateGaussianStep_variance a L F hF 1 1 h₁ h₂ H (neg_pos.mpr hv.2)
    simpa only [g, f, Function.comp_def, id_eq, mul_neg_one] using
      (hd.comp v (hasDerivAt_id v).neg).hasDerivWithinAt (s := Ici v)
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hf.continuousOn hd
    (fun v _ => by rw [norm_neg]; exact hgen (-v)) 0 (by norm_num)
  change ‖g (-0) - g (-(-1))‖ ≤ C * (0 - -1) at h
  have hz : (0 : ℝ) • L = 0 := by
    ext z
    simp
  rw [show g (-0) = F H by simp only [g, neg_zero, Real.sqrt_zero, hz,
      finiteStateGaussianStep_zero_input],
    show g (-(-1)) = finiteStateGaussianStep a L F H by
      simp only [g, neg_neg, Real.sqrt_one, one_smul],
    Real.norm_eq_abs, abs_sub_comm] at h
  simpa [C] using h

private theorem grid_clock_abs_sub_le {m : ℕ} (R S W : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (hS : ∀ i, Monotone (S.clock i))
    (hW : ∀ i, Monotone (W.clock i))
    (hcl : ∀ i q, S.clock i q = R.clock i q + W.clock i q)
    (V : Configuration m → ℝ) (a : ℕ → ℝ) (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1)
    (hanti : Antitone a) (q : ℕ → Level) (hq : Antitone q)
    (j : ℕ) (H : FiniteStateField (Configuration m)) :
    let U (Q : CascadeRow m) := finiteStateGaussianTerminalCascade V a
      (fun l => rowGaussianInput Q (q (l + 1)) (q l))
    |U S j H - U R j H| ≤ ((m : ℝ) * ‖rowGaussianEnergy m‖ ^ 2) * rowClockIncrement W (q j) (q 0) := by
  let U (Q : CascadeRow m) := finiteStateGaussianTerminalCascade V a
    (fun l => rowGaussianInput Q (q (l + 1)) (q l))
  let K := (m : ℝ) * ‖rowGaussianEnergy m‖ ^ 2
  have hLip (Q : CascadeRow m) (j : ℕ) : LipschitzWith 1 (U Q j) :=
    finiteStateGaussianTerminalCascade_lipschitz V a (fun l => (ha l).1) _ j
  change |U S j H - U R j H| ≤ K * rowClockIncrement W (q j) (q 0)
  induction j generalizing H with
  | zero => simp [U, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade]
  | succ j ih =>
    let b := q j
    let c := q (j + 1)
    have hcb : c ≤ b := hq (Nat.le_succ j)
    let L := rowGaussianInput R c b
    let M := rowGaussianInput W c b
    let A := rowGaussianInput S c b
    let G := finiteStateGaussianStep (a j) M (U R j)
    have hG : LipschitzWith 1 G :=
      finiteStateGaussianStep_lipschitz _ (hLip R j) _ (ha j).1 _
    have hF := contDiff_two_finiteStateGaussianTerminalCascade V a (fun l => (ha l).1)
      (fun l => rowGaussianInput R (q (l + 1)) (q l)) j
    have hB (Y : FiniteStateField (Configuration m)) :
        ‖fderiv ℝ (fderiv ℝ (U R j)) Y‖ ≤ 1 := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact norm_finiteStateCascade_secondJet_le_one V a (fun l => (ha l).1)
        (ha 0).2 hanti _ j Y
    have hlocal (Y : FiniteStateField (Configuration m)) :
        |G Y - U R j Y| ≤ K * rowClockIncrement W c b := by
      apply (gaussian_step_abs_sub_le (a j) (by simpa only [abs_of_nonneg (ha j).1] using (ha j).2)
        M _ hF (hLip R j) hB Y).trans
      simp only [Fintype.card_fin]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (rowGaussianInput_norm_sq_le W hW hcb) (Nat.cast_nonneg _)
    have hconv :
        finiteStateGaussianStep (a j) L G H = finiteStateGaussianStep (a j) A (U R j) H := by
      apply finiteStateGaussianStep_convolution_of_covariance (a j) L M A _ _ (hLip R j) H
      intro σ τ
      dsimp only [L, M, A]
      rw [rowGaussianInput_covariance S hS hcb, rowGaussianInput_covariance R hR hcb,
        rowGaussianInput_covariance W hW hcb, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcl i b, hcl i c]
      ring
    change |finiteStateGaussianStep (a j) A (U S j) H -
      finiteStateGaussianStep (a j) L (U R j) H| ≤ _
    let T := finiteStateGaussianStep (a j) A (U R j) H
    calc
      _ ≤ |finiteStateGaussianStep (a j) A (U S j) H - T| +
        |T - finiteStateGaussianStep (a j) L (U R j) H| := abs_sub_le _ _ _
      _ ≤ K * rowClockIncrement W b (q 0) + K * rowClockIncrement W c b := by
        apply add_le_add
        · exact rowGaussianStep_input_abs_sub_le S c b _ _ (hLip S j) (hLip R j)
            H _ (ha j).1 _ ih
        · rw [show T = finiteStateGaussianStep (a j) L G H from hconv.symm]
          exact rowGaussianStep_input_abs_sub_le R c b _ _ hG (hLip R j)
            H _ (ha j).1 _ hlocal
      _ = _ := by
        rw [← mul_add, add_comm (rowClockIncrement W b (q 0)), rowClockIncrement_add]

private def bondInput {m : ℕ} (R : CascadeRow m) :
    FiniteStateGaussianInput (Edge m) →L[ℝ] FiniteStateField (Configuration m) :=
  (SKUpper.rowBondLinear R).comp (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap

private theorem bondInput_eq_native {m : ℕ} (R : CascadeRow m) :
    bondInput R = rowBondGaussianInput R := by
  apply ContinuousLinearMap.ext
  intro z
  ext σ
  rw [rowBondGaussianInput_apply]
  change (∑ e : Edge m, (Real.sqrt (R.bondVar e) * Paper.spinSign (σ e.val.1) *
    Paper.spinSign (σ e.val.2)) * z e) = _
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem bondInput_covariance {m : ℕ} (R : CascadeRow m)
    (hR : ∀ e, 0 ≤ R.bondVar e) (σ τ : Configuration m) :
    finiteStateSpectralCovariance (bondInput R) σ τ =
      ∑ e : Edge m, R.bondVar e *
        (Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)) *
        (Paper.spinSign (τ e.val.1) * Paper.spinSign (τ e.val.2)) := by
  rw [bondInput_eq_native, rowBondGaussianInput_covarianceV4 R hR]
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem bondInput_norm_sq_le {m : ℕ} (R : CascadeRow m)
    (hR : ∀ e, 0 ≤ R.bondVar e) :
    ‖bondInput R‖ ^ 2 ≤
      ((Fintype.card (Configuration m) : ℝ) * Fintype.card (Edge m)) * ∑ e, R.bondVar e := by
  let C := ((Fintype.card (Configuration m) : ℝ) * Fintype.card (Edge m)) * ∑ e, R.bondVar e
  have hC : 0 ≤ C := by dsimp [C]; positivity [Finset.sum_nonneg (s := (Finset.univ : Finset (Edge m))) (fun e _ => hR e)]
  have hop : ‖bondInput R‖ ≤ Real.sqrt C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hC, PiLp.norm_sq_eq_of_L2]
    have hσ (σ : Configuration m) :
        ‖bondInput R z σ‖ ^ 2 ≤ ((Fintype.card (Edge m) : ℝ) * ∑ e, R.bondVar e) * ‖z‖ ^ 2 := by
      let u (e : Edge m) := Real.sqrt (R.bondVar e) * Paper.spinSign (σ e.val.1) *
        Paper.spinSign (σ e.val.2) * z e
      have hu : (∑ e, u e) ^ 2 ≤ (Fintype.card (Edge m) : ℝ) * ∑ e, u e ^ 2 := by
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Edge m => (1 : ℝ)) u)
      change ‖∑ e, u e‖ ^ 2 ≤ _
      rw [Real.norm_eq_abs, sq_abs]
      apply hu.trans
      rw [mul_assoc, Finset.sum_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro e _
      have hs (b : Bool) : Paper.spinSign b ^ 2 = 1 := by cases b <;> norm_num [Paper.spinSign]
      simp only [u, mul_pow, Real.sq_sqrt (hR e), hs, mul_one]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z e) 2) (hR e)
    calc
      _ ≤ ∑ _ : Configuration m, ((Fintype.card (Edge m) : ℝ) * ∑ e, R.bondVar e) * ‖z‖ ^ 2 :=
        Finset.sum_le_sum (fun σ _ => hσ σ)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]; ring
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hC)

private def rootGrid {m : ℕ} (R : CascadeRow m) (n : ℕ) : ℝ :=
  let q := SKUpper.dyadicLevel 0 (2 ^ n)
  finiteStateGaussianStep R.s (bondInput R)
    (finiteStateGaussianTerminalCascade (rowEnergy R 0 0)
      (fun l => Paper.parisiCDF R.μ (q (l + 1)))
      (fun l => rowGaussianInput R (q (l + 1)) (q l)) (2 ^ n)) 0

private theorem exp_rootGrid {m : ℕ} (R : CascadeRow m) (n : ℕ) :
    Real.exp (R.s * rootGrid R n) =
      ∫ g, Real.exp (R.s * gridPotential R g 0 (2 ^ n) (2 ^ n) 0) ∂couplingLaw m := by
  let q := SKUpper.dyadicLevel 0 (2 ^ n)
  let F := finiteStateGaussianTerminalCascade (rowEnergy R 0 0)
    (fun l => Paper.parisiCDF R.μ (q (l + 1)))
    (fun l => rowGaussianInput R (q (l + 1)) (q l)) (2 ^ n)
  have hF : LipschitzWith 1 F :=
    finiteStateGaussianTerminalCascade_lipschitz _ _ (fun _ => Paper.parisiCDF_nonneg _ _) _ _
  change Real.exp (R.s * finiteStateGaussianStep R.s (bondInput R) F 0) = _
  rw [exp_mul_finiteStateGaussianStep _ _ F hF]
  have hU (g : Couplings m) :
      gridPotential R g 0 (2 ^ n) (2 ^ n) 0 = F (SKUpper.rowBondLinear R g) := by
    rw [gridPotential_eq_markedGridPotential, markedGridPotential_eq_finiteStateGaussianTerminalCascade]
    have hE : rowEnergy R g 0 = fun σ => rowEnergy R 0 0 σ + SKUpper.rowBondLinear R g σ :=
      funext (SKUpper.rowBondLinear_add R g)
    rw [hE, finiteStateGaussianTerminalCascade_terminal_add]
    simp only [WithLp.toLp_zero, map_zero, zero_add]
    rfl
  simp only [hU, zero_add]
  change _ = ∫ g, Real.exp (R.s * F (SKUpper.rowBondLinear R g))
    ∂(Measure.pi (fun _ : Edge m => gaussianReal 0 1))
  rw [← stdGaussian_map_ofLp, integral_map (WithLp.measurable_ofLp 2 _).aemeasurable]
  · rfl
  · exact (hF.continuous.comp (SKUpper.rowBondLinear R).continuous).measurable.const_mul
      R.s |>.exp |>.aestronglyMeasurable

private theorem tendsto_exp_rootGrid {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    Tendsto (fun n => Real.exp (R.s * rootGrid R n)) atTop (𝓝 (rootNormalizer R)) := by
  simp only [exp_rootGrid, rootNormalizer]
  have hc : ∀ i, Monotone (R.clock i) := fun i => (hR.2.2.2 i).2.1
  let V := fun g => Real.exp (R.s * rowAnnealedTail R g 0 0)
  apply tendsto_integral_of_dominated_convergence (bound := V)
  · intro n
    exact ((rowRoot_integrable_of_admissible R hR).2 n).1.aestronglyMeasurable
  · exact rowAnnealed_root_integrable R hc hR.1.2.le
  · intro n
    exact .of_forall fun g => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (gridPotential_root_annealed_bound R hc g n) hR.1.1.le)
  · exact .of_forall fun g =>
      (Real.continuous_exp.tendsto _).comp ((SKUpper.tendsto_gridPotential R hR g 0 0).const_mul R.s)

private theorem gaussian_step_continuation_abs_sub_le {S I : Type} [Fintype S] [Fintype I]
    (a : ℝ) (ha : 0 ≤ a) (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (F G : FiniteStateField S → ℝ) (hF : LipschitzWith 1 F) (hG : LipschitzWith 1 G)
    (C : ℝ) (h : ∀ X, |F X - G X| ≤ C) (H : FiniteStateField S) :
    |finiteStateGaussianStep a L F H - finiteStateGaussianStep a L G H| ≤ C := by
  have addConst (U : FiniteStateField S → ℝ) (hU : LipschitzWith 1 U) :
      finiteStateGaussianStep a L (fun X => U X + C) H = finiteStateGaussianStep a L U H + C :=
    OverlapPaper.sourceLogAverage_add_const _ a _ C
      (integrable_finiteStateGaussian_lipschitz U hU L H)
      (integrable_exp_finiteStateGaussian_lipschitz U hU L H a)
  have leStep (U V : FiniteStateField S → ℝ) (hU : LipschitzWith 1 U) (hV : LipschitzWith 1 V)
      (hUV : ∀ X, U X - V X ≤ C) : finiteStateGaussianStep a L U H - finiteStateGaussianStep a L V H ≤ C := by
    apply sub_le_iff_le_add.mpr
    rw [add_comm C, ← addConst V hV]
    have hVC : LipschitzWith 1 (fun X => V X + C) :=
      lipschitzWith_iff_dist_le_mul.mpr fun X Y => by
        simpa only [dist_add_right] using hV.dist_le_mul X Y
    apply finiteStateGaussianStep_mono a ha L U _ hU hVC
    exact fun X => by simpa only [add_comm C] using (sub_le_iff_le_add.mp (hUV X))
  apply abs_sub_le_iff.mpr
  exact ⟨leStep F G hF hG (fun X => (abs_sub_le_iff.mp (h X)).1),
    leStep G F hG hF (fun X => (abs_sub_le_iff.mp (h X)).2)⟩

set_option maxHeartbeats 800000 in

private theorem log_rootNormalizer_abs_sub_le {m : ℕ} (R S W : CascadeRow m)
    (hR : AdmissibleRow R) (hS : AdmissibleRow S)
    (hW : ∀ i, Monotone (W.clock i)) (hV : ∀ e, 0 ≤ W.bondVar e)
    (hcl : ∀ i q, S.clock i q = R.clock i q + W.clock i q)
    (hv : ∀ e, S.bondVar e = R.bondVar e + W.bondVar e)
    (hshift : S.bondShift = R.bondShift) (hμ : S.μ = R.μ) (hs : S.s = R.s) :
    |Real.log (rootNormalizer S) - Real.log (rootNormalizer R)| ≤ R.s *
      (((m : ℝ) * ‖rowGaussianEnergy m‖ ^ 2) * rowClockIncrement W 0 1 +
        ((Fintype.card (Edge m) : ℝ) *
          ((Fintype.card (Configuration m) : ℝ) * Fintype.card (Edge m))) * ∑ e, W.bondVar e) := by
  have hlim (Q : CascadeRow m) (hQ : AdmissibleRow Q) :
      Tendsto (fun n => Q.s * rootGrid Q n) atTop (𝓝 (Real.log (rootNormalizer Q))) := by
    simpa only [Real.log_exp] using (tendsto_exp_rootGrid Q hQ).log
      (rowRoot_integrable_of_admissible Q hQ).1.2.ne'
  apply le_of_tendsto (((hlim S hS).sub (hlim R hR)).abs)
  apply Filter.Eventually.of_forall
  intro n
  let q := SKUpper.dyadicLevel 0 (2 ^ n)
  let a (l : ℕ) := Paper.parisiCDF R.μ (q (l + 1))
  have hq : Antitone q := SKUpper.dyadicLevel_antitone 0 (2 ^ n)
  have ha (l : ℕ) : a l ∈ Icc (0 : ℝ) 1 :=
    ⟨Paper.parisiCDF_nonneg _ _, Paper.parisiCDF_le_one _ _⟩
  have hanti : Antitone a := fun _ _ hj => Paper.parisiCDF_monotone _ (hq (Nat.succ_le_succ hj))
  let L (Q : CascadeRow m) (l : ℕ) := rowGaussianInput Q (q (l + 1)) (q l)
  let V := rowEnergy R 0 0
  let F (Q : CascadeRow m) := finiteStateGaussianTerminalCascade V a (L Q) (2 ^ n)
  have hL (Q : CascadeRow m) : LipschitzWith 1 (F Q) :=
    finiteStateGaussianTerminalCascade_lipschitz V a (fun l => (ha l).1) (L Q) _
  have hclBound (Y : FiniteStateField (Configuration m)) :
      |F S Y - F R Y| ≤ ((m : ℝ) * ‖rowGaussianEnergy m‖ ^ 2) * rowClockIncrement W 0 1 := by
    have h := grid_clock_abs_sub_le R S W (fun i => (hR.2.2.2 i).2.1)
      (fun i => (hS.2.2.2 i).2.1) hW hcl V a ha hanti q hq (2 ^ n) Y
    dsimp only at h
    rw [show q 0 = 1 from SKUpper.dyadicLevel_zero _ _,
      show q (2 ^ n) = 0 from SKUpper.dyadicLevel_end _ _ (by positivity)] at h
    exact h
  have hVS : rowEnergy S 0 0 = V := by
    funext σ
    simp [V, rowEnergy, hshift]
  have hfirst : rootGrid S n = finiteStateGaussianStep R.s (bondInput S) (F S) 0 := by
    simp only [rootGrid, hs, hVS, hμ, F, a, L, q]
  have hsecond : rootGrid R n = finiteStateGaussianStep R.s (bondInput R) (F R) 0 := rfl
  rw [hs, ← mul_sub, abs_mul, abs_of_nonneg hR.1.1.le]
  apply mul_le_mul_of_nonneg_left _ hR.1.1.le
  rw [hfirst, hsecond]
  let G := finiteStateGaussianStep R.s (bondInput W) (F R)
  have hG : LipschitzWith 1 G :=
    finiteStateGaussianStep_lipschitz _ (hL R) _ hR.1.1.le _
  have hsame :
      finiteStateGaussianStep R.s (bondInput R) G 0 = finiteStateGaussianStep R.s (bondInput S) (F R) 0 := by
    apply finiteStateGaussianStep_convolution_of_covariance _ _ _ _ _ _ (hL R) 0
    intro σ τ
    rw [bondInput_covariance S hS.2.2.1, bondInput_covariance R hR.2.2.1,
      bondInput_covariance W hV, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [hv e]
    ring
  have hbound (Y : FiniteStateField (Configuration m)) :
      |G Y - F R Y| ≤ ((Fintype.card (Edge m) : ℝ) *
          ((Fintype.card (Configuration m) : ℝ) * Fintype.card (Edge m))) * ∑ e, W.bondVar e := by
    have hB (X : FiniteStateField (Configuration m)) : ‖fderiv ℝ (fderiv ℝ (F R)) X‖ ≤ 1 := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact norm_finiteStateCascade_secondJet_le_one V a (fun l => (ha l).1)
        (ha 0).2 hanti (L R) _ X
    apply (gaussian_step_abs_sub_le _ (by simpa [abs_of_pos hR.1.1] using hR.1.2.le)
      (bondInput W) (F R) (contDiff_two_finiteStateGaussianTerminalCascade _ _
        (fun l => (ha l).1) _ _) (hL R) hB Y).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (bondInput_norm_sq_le W hV) (Nat.cast_nonneg _)
  let mid := finiteStateGaussianStep R.s (bondInput S) (F R) 0
  apply (abs_sub_le _ mid _).trans
  apply add_le_add
  · exact gaussian_step_continuation_abs_sub_le R.s hR.1.1.le (bondInput S)
      (F S) (F R) (hL S) (hL R) _ hclBound 0
  · rw [show mid = finiteStateGaussianStep R.s (bondInput R) G 0 from hsame.symm]
    exact gaussian_step_continuation_abs_sub_le R.s hR.1.1.le (bondInput R)
      G (F R) hG (hL R) _ hbound 0

private theorem sourceAxis_diff (ζ : SourceParameters) (color c : Fin 2) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (sourceAxis ζ color y c : ℝ) - (sourceAxis ζ color x c : ℝ) =
      if c = color then y - x else 0 := by
  by_cases hc : c = color
  · subst c
    change ((Function.update ζ color (sourceParameter y)) color : ℝ) -
      ((Function.update ζ color (sourceParameter x)) color : ℝ) = _
    simp [Function.update_self, sourceParameter, projIcc_of_mem _ hx, projIcc_of_mem _ hy]
  · simp [sourceAxis, hc]

private def fieldGain (D : Trial) (color : Fin 2) (i : Fin ((D.N - 1) + 2))
    (q : Level) : ℝ :=
  if i.val < D.N - 1 then 0 else
    if (if i.val = D.N - 1 then (0 : Fin 2) else 1) = color then
      incidentVariance D * extendedMean D q else 0

private def bondGain (D : Trial) (color : Fin 2) (e : Edge ((D.N - 1) + 2)) : ℝ :=
  if e.val.2.val < D.N - 1 then 0 else
    if e.val.1.val < D.N - 1 then
      if (if e.val.2.val = D.N - 1 then (0 : Fin 2) else 1) = color then
        incidentVariance D / ((D.N - 1 : ℕ) : ℝ) else 0
    else 0

private theorem fieldGain_mono (D : Trial) (color : Fin 2)
    (hM : Monotone (extendedMean D)) (i : Fin ((D.N - 1) + 2)) :
    Monotone (fieldGain D color i) := by
  unfold fieldGain
  split_ifs <;> first
    | exact monotone_const
    | exact fun _ _ h => mul_le_mul_of_nonneg_left (hM h) (incidentVariance_nonneg D)

private theorem bondGain_nonneg (D : Trial) (color : Fin 2) (e : Edge ((D.N - 1) + 2)) :
    0 ≤ bondGain D color e := by
  unfold bondGain
  split_ifs <;> first | exact le_rfl | exact div_nonneg (incidentVariance_nonneg D) (Nat.cast_nonneg _)

private theorem source_row_clock_gain (D : Trial) (ζ : SourceParameters) (color : Fin 2) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (i : Fin ((D.N - 1) + 2))
    (q : Level) :
    (twoProbeRow D (sourceAxis ζ color x)).clock i q =
      (twoProbeRow D (sourceAxis ζ color y)).clock i q + (y - x) * fieldGain D color i q := by
  have h (c : Fin 2) :
      (1 - (sourceAxis ζ color x c : ℝ)) * incidentVariance D * extendedMean D q =
        (1 - (sourceAxis ζ color y c : ℝ)) * incidentVariance D * extendedMean D q +
          (y - x) * (if c = color then incidentVariance D * extendedMean D q else 0) := by
    have hd := sourceAxis_diff ζ color c hx hy
    split_ifs with hc
    · rw [ite_eq_left hc] at hd
      linear_combination hd * incidentVariance D * extendedMean D q
    · rw [ite_eq_right hc] at hd
      linear_combination hd * incidentVariance D * extendedMean D q
  by_cases hi : i.val < D.N - 1
  · simp [twoProbeRow, fieldGain, hi]
  · by_cases hj : i.val = D.N - 1
    · simp only [twoProbeRow, fieldGain, hj, lt_irrefl, ite_true, ite_false, h 0, add_assoc]
    · simp only [twoProbeRow, fieldGain, hi, hj, ite_false, h 1, add_assoc]

private theorem source_row_bond_gain (D : Trial) (ζ : SourceParameters) (color : Fin 2) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (e : Edge ((D.N - 1) + 2)) :
    (twoProbeRow D (sourceAxis ζ color y)).bondVar e =
      (twoProbeRow D (sourceAxis ζ color x)).bondVar e + (y - x) * bondGain D color e := by
  have h (c : Fin 2) :
      (sourceAxis ζ color y c : ℝ) * incidentVariance D / ((D.N - 1 : ℕ) : ℝ) =
        (sourceAxis ζ color x c : ℝ) * incidentVariance D / ((D.N - 1 : ℕ) : ℝ) +
          (y - x) * (if c = color then incidentVariance D / ((D.N - 1 : ℕ) : ℝ) else 0) := by
    have hd := sourceAxis_diff ζ color c hx hy
    split_ifs with hc
    · rw [ite_eq_left hc] at hd
      linear_combination hd * (incidentVariance D / ((D.N - 1 : ℕ) : ℝ))
    · rw [ite_eq_right hc] at hd
      linear_combination hd * (incidentVariance D / ((D.N - 1 : ℕ) : ℝ))
  by_cases hi : e.val.2.val < D.N - 1
  · simp [twoProbeRow, bondGain, hi]
  · by_cases hj : e.val.1.val < D.N - 1
    · by_cases hk : e.val.2.val = D.N - 1
      · simpa only [twoProbeRow, bondGain, hj, hk, lt_irrefl, ite_true, ite_false] using h 0
      · simpa only [twoProbeRow, bondGain, hi, hj, hk, ite_true, ite_false] using h 1
    · simp [twoProbeRow, bondGain, hi, hj]

set_option maxHeartbeats 1100000 in
public theorem roundedSourceRootBoundsV4
    (D : Trial) (hM : Monotone (extendedMean D)) {L : ℝ≥0}
    (hL : LipschitzWith L (extendedMean D)) {k : ℕ}
    (H : HistoryTree k) (ζ : SourceParameters) (color : Fin 2) :
    let Z j x := rootNormalizer ((sourceMesh H.original).row (twoProbeRow D (sourceAxis ζ color x)) j)
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      (∀ j x, x ∈ Icc (0 : ℝ) 1 → |Z j x| ≤ B) ∧
      ∀ j x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → |Z j y - Z j x| ≤ C * |y - x| := by
  let m := (D.N - 1) + 2
  let M := sourceMesh H.original
  let R (x : ℝ) := twoProbeRow D (sourceAxis ζ color x)
  let S (j : ℕ) (x : ℝ) := M.row (R x) j
  let Z (j : ℕ) (x : ℝ) := rootNormalizer (S j x)
  let A := (m : ℝ) * ‖rowGaussianEnergy m‖ ^ 2
  let C := (Fintype.card (Edge m) : ℝ) *
    ((Fintype.card (Configuration m) : ℝ) * Fintype.card (Edge m))
  let Lf := A * ∑ i, (fieldGain D color i 1 - fieldGain D color i 0)
  let Lb := C * ∑ e, bondGain D color e
  let K := D.s * (Lf + Lb)
  have hK : 0 ≤ K := by
    exact mul_nonneg D.floorRange.1.le (add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        sub_nonneg.mpr (fieldGain_mono D color hM i (by norm_num))))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => bondGain_nonneg D color e)))
  have hr (x : ℝ) : AdmissibleRow (R x) := twoProbeRow_admissible D _ hM hL
  have hS (j : ℕ) (x : ℝ) : AdmissibleRow (S j x) := SKUpper.admissible_rounded _ (hr x) M j
  have hZ (j : ℕ) (x : ℝ) : 0 < Z j x := (rowRoot_integrable_of_admissible _ (hS j x)).1.2
  have hordered (j : ℕ) (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
      (hxy : x ≤ y) :
      |Real.log (Z j y) - Real.log (Z j x)| ≤ K * (y - x) := by
    let U : CascadeRow m := { S j y with clock := (S j x).clock }
    let Wf : CascadeRow m := { U with
      bondVar := fun _ => 0, clock := fun i q => (y - x) * fieldGain D color i q }
    let Wb : CascadeRow m := { U with
      bondVar := fun e => (y - x) * bondGain D color e, clock := fun _ _ => 0 }
    have hU : AdmissibleRow U := ⟨(hS j y).1, (hS j y).2.1, (hS j y).2.2.1, (hS j x).2.2.2⟩
    have hf := log_rootNormalizer_abs_sub_le (S j y) U Wf (hS j y) hU
      (fun i _ _ h => mul_le_mul_of_nonneg_left (fieldGain_mono D color hM i h) (sub_nonneg.mpr hxy))
      (fun _ => le_rfl) (source_row_clock_gain D ζ color hx hy)
      (fun e => by change (S j y).bondVar e = (S j y).bondVar e + 0; simp) rfl rfl rfl
    have hb := log_rootNormalizer_abs_sub_le (S j x) U Wb (hS j x) hU
      (fun _ => monotone_const) (fun e => mul_nonneg (sub_nonneg.mpr hxy) (bondGain_nonneg D color e))
      (fun i q => by change (S j x).clock i q = (S j x).clock i q + 0; simp)
      (source_row_bond_gain D ζ color hx hy) rfl rfl rfl
    have hfc : rowClockIncrement Wf 0 1 = (y - x) * ∑ i, (fieldGain D color i 1 - fieldGain D color i 0) := by
      simp only [rowClockIncrement, Wf, Finset.mul_sum, mul_sub]
      rfl
    have hbc : (∑ e, Wb.bondVar e) = (y - x) * ∑ e, bondGain D color e := by
      simp only [Wb, Finset.mul_sum]
      rfl
    have hf' : |Real.log (rootNormalizer U) - Real.log (Z j y)| ≤ D.s * (Lf * (y - x)) := by
      rw [hfc] at hf
      simp only [Wf, Finset.sum_const_zero, mul_zero, add_zero] at hf
      rw [show (S j y).s = D.s from rfl] at hf
      convert hf using 1
      dsimp only [Lf, A, m]
      ring
    have hb' : |Real.log (rootNormalizer U) - Real.log (Z j x)| ≤ D.s * (Lb * (y - x)) := by
      rw [hbc] at hb
      simp only [rowClockIncrement, Wb, sub_self, Finset.sum_const_zero, mul_zero, zero_add] at hb
      rw [show (S j x).s = D.s from rfl] at hb
      convert hb using 1
      dsimp only [Lb, C, m]
      ring
    have ht := abs_sub_le (Real.log (Z j y)) (Real.log (rootNormalizer U)) (Real.log (Z j x))
    rw [abs_sub_comm (Real.log (Z j y)) (Real.log (rootNormalizer U))] at ht
    exact ht.trans ((add_le_add hf' hb').trans_eq (by unfold K; ring))
  have hlog (j : ℕ) (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      |Real.log (Z j y) - Real.log (Z j x)| ≤ K * |y - x| := by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hordered j x y hx hy hxy
    · rw [abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm]
      exact hordered j y x hy hx hyx
  obtain ⟨B₀, hB₀⟩ := (rounded_root_value (R 0) (hr 0) M).bddAbove_range
  have hB (j : ℕ) : Z j 0 ≤ B₀ := hB₀ ⟨j, rfl⟩
  have hbpos : 0 < B₀ := (hZ 0 0).trans_le (hB 0)
  have hcap (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Real.log (Z j x) ∈ Iic (Real.log B₀ + K) := by
    have hh := (abs_sub_le_iff.mp (hordered j 0 x (by norm_num) hx hx.1)).1
    have hZ₀ := Real.log_le_log (hZ j 0) (hB j)
    have hKx := mul_le_mul_of_nonneg_left hx.2 hK
    simp only [mem_Iic, sub_zero] at hh ⊢
    linarith
  let B := Real.exp (Real.log B₀ + K)
  refine ⟨B, B * K, (Real.exp_pos _).le, mul_nonneg (Real.exp_pos _).le hK, ?_, ?_⟩
  · intro j x hx
    rw [show |Z j x| = Z j x from abs_of_pos (hZ j x), ← Real.exp_log (hZ j x)]
    exact Real.exp_le_exp.mpr (hcap j x hx)
  intro j u v hu hv
  change |Z j v - Z j u| ≤ (B * K) * |v - u|
  rw [← Real.exp_log (hZ j v), ← Real.exp_log (hZ j u)]
  have hh := (convex_Iic (Real.log B₀ + K)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => Real.differentiableAt_exp (x := t))
    (fun t (ht : t ∈ Iic (Real.log B₀ + K)) => by
      rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ht) (hcap j u hu) (hcap j v hv)
  simp only [Real.norm_eq_abs] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (hlog j u v hu hv) (Real.exp_pos _).le).trans_eq (by ring))

public theorem profileScoreBound_of_rowTestLipschitzV4
    (D : Trial) (hM : Monotone (extendedMean D)) {L : ℝ≥0}
    (hL : LipschitzWith L (extendedMean D)) {k : ℕ}
    (H : HistoryTree k) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    (J : ℝ) (hJ : 0 ≤ J)
    (hTest :
      let M := sourceMesh H.original
      let F j x := rowTestValue D (M.row (twoProbeRow D (sourceAxis ζ color x)) j) (M.tree H.original j) P
      ∀ j x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → |F j y - F j x| ≤ J * |y - x|) :
    ∃ B : ℝ, ∀ j x, x ∈ Icc (0 : ℝ) 1 →
      ‖profileSlope (profileMoment D H ζ color P) j x‖ ≤ B := by
  let M := sourceMesh H.original
  let R (j : ℕ) (x : ℝ) := M.row (twoProbeRow D (sourceAxis ζ color x)) j
  let T (j : ℕ) := M.tree H.original j
  let Z (j : ℕ) (x : ℝ) := rootNormalizer (R j x)
  let F (j : ℕ) (x : ℝ) := rowTestValue D (R j x) (T j) P
  obtain ⟨B, C, hB, hC, hZ, hLip⟩ := roundedSourceRootBoundsV4 D hM hL H ζ color
  obtain ⟨K, hK⟩ := (Set.finite_range fun σ : Fin k → SourceSpin D => |P σ|).bddAbove
  let K₀ := max 0 K
  have hK₀ : 0 ≤ K₀ := le_max_left _ _
  have hF (j : ℕ) (x : ℝ) : |F j x| ≤ K₀ := by
    have hr := SKUpper.admissible_rounded _ (twoProbeRow_admissible D (sourceAxis ζ color x) hM hL) M j
    let _ := (normalizedRowLawsV3.1 _ _ hr).2.2.2.2.2.2.2 (T j).depth (T j).level (T j).tree
      (T j).schedule.2.1 (T j).schedule.1 (T j).schedule.2.2
    unfold F rowTestValue
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K₀)
      (Filter.Eventually.of_forall fun y => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      exact (hK ⟨_, rfl⟩).trans (le_max_right _ _)
    · rw [probReal_univ, mul_one]
  refine ⟨B * J + C * K₀, fun j x hx => ?_⟩
  apply norm_derivWithin_unit_le (add_nonneg (mul_nonneg hB hJ) (mul_nonneg hC hK₀)) _ hx
  intro u hu v hv
  change |Z j v * F j v - Z j u * F j u| ≤ _
  rw [show Z j v * F j v - Z j u * F j u =
    Z j v * (F j v - F j u) + (Z j v - Z j u) * F j u by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  calc
    _ ≤ B * (J * |v - u|) + (C * |v - u|) * K₀ := add_le_add
      (mul_le_mul (hZ j v hv) (hTest j u v hu hv) (abs_nonneg _) hB)
      (mul_le_mul (hLip j u v hu hv) (hF j u) (abs_nonneg _) (by positivity))
    _ = _ := by ring

public theorem constantProfileScoreBoundV4
    (D : Trial) (hM : Monotone (extendedMean D)) {L : ℝ≥0}
    (hL : LipschitzWith L (extendedMean D)) {k : ℕ}
    (H : HistoryTree k) (ζ : SourceParameters) (color : Fin 2) :
    ∃ B : ℝ, ∀ j x, x ∈ Icc (0 : ℝ) 1 →
      ‖profileSlope (profileMoment D H ζ color (fun _ => 1)) j x‖ ≤ B := by
  apply profileScoreBound_of_rowTestLipschitzV4 D hM hL H ζ color (fun _ => 1) 0 (by norm_num)
  dsimp only
  intro j x y _ _
  rw [rounded_spin_one D H.original _ (twoProbeRow_admissible D (sourceAxis ζ color x) hM hL),
    rounded_spin_one D H.original _ (twoProbeRow_admissible D (sourceAxis ζ color y) hM hL)]
  simp

end SKUpper.Marked
