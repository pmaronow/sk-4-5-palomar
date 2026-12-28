module
public import SKUpper.MarkedAdapters.SourceRetainedHeatV3
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import FourPapersCommon.GenericFiniteStateCascadeGeneratorMean
import FourPapersCommon.FiniteStateCascadeUniformHessian
import FourPapersCommon.FiniteCascadeTreeFeatureLaw
import FourPapersCommon.FiniteProductInterchange
import OverlapPaper.ReplicaSourceSiteBaselineStep
import QuantitativeFollowup.VectorSupportContact
import QuantitativeFollowup.FollowupVariationalSourceFacts
import QuantitativeFollowup.MeanIncrementGeometry
import QuantitativeFollowup.VectorConcentratingStieltjes
import QuantitativeFollowup.VectorTerminalOverlap

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper
open scoped NNReal Topology BigOperators ContDiff

namespace SKUpper.W.K_marked_finite_profile_score_bound_27f2e0cdf700

open SKUpper SKUpper.Marked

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

private theorem symmetric_second_difference_le {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hd : Differentiable ℝ f)
    (hLip : LipschitzWith 1 (fderiv ℝ f)) (x w : E) :
    |f (x + w) + f (x - w) - 2 * f x| ≤ 2 * ‖w‖ ^ 2 := by
  have h (v : E) : |f (x + v) - f x - (fderiv ℝ f x) v| ≤ ‖v‖ ^ 2 := by
    let g (y : E) := f y - f x - (fderiv ℝ f x) (y - x)
    let S := Metric.closedBall x ‖v‖
    have hderiv (y : E) (_ : y ∈ S) :
        HasFDerivWithinAt g (fderiv ℝ f y - fderiv ℝ f x) S y := by
      apply HasFDerivAt.hasFDerivWithinAt
      have hh := (((fderiv ℝ f x).hasFDerivAt).comp y
        ((hasFDerivAt_id y).sub (hasFDerivAt_const x y)))
      simpa only [g, Function.comp_def, Pi.sub_def, Pi.sub_apply, id_eq, sub_zero, ContinuousLinearMap.comp_id] using
        (((hd y).hasFDerivAt.sub_const (f x)).sub hh)
    have hbound (y : E) (hy : y ∈ S) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ ‖v‖ := by
      exact (by simpa only [NNReal.coe_one, one_mul] using hLip.norm_sub_le y x :
        ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ ‖y - x‖).trans
        (by simpa only [S, Metric.mem_closedBall, dist_eq_norm] using hy)
    have hx : x ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
    have hv : x + v ∈ S := by
      simp only [S, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, le_rfl]
    have hb := (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound hx hv
    simpa only [g, Real.norm_eq_abs, add_sub_cancel_left, sub_self, map_zero, sub_zero, pow_two] using hb
  have he :
      f (x + w) + f (x - w) - 2 * f x =
        (f (x + w) - f x - (fderiv ℝ f x) w) +
          (f (x + -w) - f x - (fderiv ℝ f x) (-w)) := by
    rw [← sub_eq_add_neg, map_neg]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (h w) (h (-w))).trans_eq (by rw [norm_neg]; ring))

private theorem potential_clock_abs_sub_le {m : ℕ} (R S W : CascadeRow m)
    (hR : AdmissibleRow R) (hS : AdmissibleRow S) (hW : ∀ i, Monotone (W.clock i))
    (hcl : ∀ i q, S.clock i q = R.clock i q + W.clock i q)
    (hμ : S.μ = R.μ) (g : Couplings m) (hE : rowEnergy S g 0 = rowEnergy R g 0)
    (a : Level) (x : Fin m → ℝ) :
    |rowPotential S g a x - rowPotential R g a x| ≤
      ((m : ℝ) * ‖rowGaussianEnergy m‖ ^ 2) * rowClockIncrement W a 1 := by
  apply le_of_tendsto ((SKUpper.tendsto_gridPotential S hS g a x).sub
    (SKUpper.tendsto_gridPotential R hR g a x)).abs
  apply Filter.Eventually.of_forall
  intro n
  let q := SKUpper.dyadicLevel a (2 ^ n)
  have hq : Antitone q := SKUpper.dyadicLevel_antitone a (2 ^ n)
  have hq₀ : q 0 = 1 := SKUpper.dyadicLevel_zero a (2 ^ n)
  have hq₁ : q (2 ^ n) = a := SKUpper.dyadicLevel_end a (2 ^ n) (by positivity)
  simp only [gridPotential_eq_markedGridPotential, markedGridPotential_eq_finiteStateGaussianTerminalCascade,
    hμ, hE]
  have h := grid_clock_abs_sub_le R S W
    (fun i => (hR.2.2.2 i).2.1) (fun i => (hS.2.2.2 i).2.1) hW hcl
    (rowEnergy R g 0) (fun j => Paper.parisiCDF R.μ (q (j + 1)))
    (fun _ => ⟨Paper.parisiCDF_nonneg _ _, Paper.parisiCDF_le_one _ _⟩)
    (fun _ _ hj => Paper.parisiCDF_monotone _ (hq (Nat.succ_le_succ hj)))
    q hq (2 ^ n) (rowGaussianEnergy m (WithLp.toLp 2 x))
  dsimp only at h
  rw [hq₀, hq₁] at h
  exact h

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

private theorem gaussian_process_map_eq {T X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {U : T → X → ℝ} {V : T → Y → ℝ}
    (hU : IsGaussianProcess U μ) (hV : IsGaussianProcess V ν)
    (hUm : ∀ t, Measurable (U t)) (hVm : ∀ t, Measurable (V t))
    (hmean : ∀ t, (∫ x, U t x ∂μ) = ∫ y, V t y ∂ν)
    (hcov : ∀ s t, ProbabilityTheory.covariance (U s) (U t) μ =
      ProbabilityTheory.covariance (V s) (V t) ν) :
    μ.map (fun x t => U t x) = ν.map (fun y t => V t y) := by
  classical
  have hμ := isProjectiveLimit_map (P := μ) (Measurable.of_eval hUm).aemeasurable
  have hν := isProjectiveLimit_map (P := ν) (Measurable.of_eval hVm).aemeasurable
  let := hU.isProbabilityMeasure
  let := hV.isProbabilityMeasure
  have (I : Finset T) : IsFiniteMeasure (μ.map (fun x => I.restrict (U · x))) := inferInstance
  apply hμ.unique
  intro I
  rw [hν I]
  let μI := μ.map (fun x => I.restrict (U · x))
  let νI := ν.map (fun y => I.restrict (V · y))
  change νI = μI
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  let u (x : X) := WithLp.toLp 2 (I.restrict (U · x))
  let v (y : Y) := WithLp.toLp 2 (I.restrict (V · y))
  have hu : HasGaussianLaw u μ :=
    (hU.hasGaussianLaw I).map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm
  have hv : HasGaussianLaw v ν :=
    (hV.hasGaussianLaw I).map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm
  rw [MeasurableEquiv.coe_toLp, AEMeasurable.map_map_of_aemeasurable _
    (hV.hasGaussianLaw I).aemeasurable, AEMeasurable.map_map_of_aemeasurable _
    (hU.hasGaussianLaw I).aemeasurable]
  change ν.map v = μ.map u
  let := hu.isGaussian_map
  let := hv.isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map hv.aemeasurable aestronglyMeasurable_id,
      integral_map hu.aemeasurable aestronglyMeasurable_id]
    ext i
    change (EuclideanSpace.proj i) (∫ y, v y ∂ν) = (EuclideanSpace.proj i) (∫ x, u x ∂μ)
    rw [← (EuclideanSpace.proj i).integral_comp_comm hv.integrable,
      ← (EuclideanSpace.proj i).integral_comp_comm hu.integrable]
    exact (hmean i).symm
  · ext a : 1
    ext b : 1
    change covarianceBilin (ν.map v) a b = covarianceBilin (μ.map u) a b
    dsimp only [u, v, Finset.restrict_def]
    rw [covarianceBilin_apply_pi (fun i : I => (hV.hasGaussianLaw_eval i).memLp_two),
      covarianceBilin_apply_pi (fun i : I => (hU.hasGaussianLaw_eval i).memLp_two)]
    simp_rw [hcov]
  all_goals exact (WithLp.measurable_toLp 2 _).aemeasurable

set_option maxHeartbeats 650000 in
private theorem clockBrownianPath_map_add (A B : C(Level, ℝ≥0))
    (hA : Monotone A) (hB : Monotone B) :
    (Paper.canonicalBrownianMeasure.prod Paper.canonicalBrownianMeasure).map
        (fun w => clockBrownianPath A w.1 + clockBrownianPath B w.2) =
      Paper.canonicalBrownianMeasure.map (clockBrownianPath (A + B)) := by
  let P := Paper.canonicalBrownianMeasure
  let X (q : Level) := Paper.canonicalBrownian (A q)
  let Y (q : Level) := Paper.canonicalBrownian (B q)
  let W (q : Level) := Paper.canonicalBrownian ((A + B) q)
  let U (q : Level) (p : Paper.BrownianSample × Paper.BrownianSample) := X q p.1 + Y q p.2
  have hP : IsPreBrownianReal Paper.canonicalBrownian P :=
    Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal
  have hX : IsGaussianProcess X P := hP.isGaussianProcess.comp_right A
  have hY : IsGaussianProcess Y P := hP.isGaussianProcess.comp_right B
  have hW : IsGaussianProcess W P := hP.isGaussianProcess.comp_right (A + B)
  have hU : IsGaussianProcess U (P.prod P) := by
    constructor
    intro I
    change HasGaussianLaw (fun p => I.restrict (U · p)) (P.prod P)
    let f (w : Paper.BrownianSample) := I.restrict (X · w)
    let g (w : Paper.BrownianSample) := I.restrict (Y · w)
    have hf : HasGaussianLaw f P := hX.hasGaussianLaw I
    have hg : HasGaussianLaw g P := hY.hasGaussianLaw I
    have hfm : Measurable f :=
      Measurable.of_eval fun i => Paper.measurable_canonicalBrownian (A i)
    have hgm : Measurable g :=
      Measurable.of_eval fun i => Paper.measurable_canonicalBrownian (B i)
    have hfp : HasGaussianLaw (fun p : Paper.BrownianSample × Paper.BrownianSample => f p.1) (P.prod P) := by
      refine ⟨hf.aemeasurable.comp_fst, ?_⟩
      change IsGaussian ((P.prod P).map (f ∘ Prod.fst))
      rw [← Measure.map_map hfm measurable_fst,
        measurePreserving_fst.map_eq]
      exact hf.isGaussian_map
    have hgp : HasGaussianLaw (fun p : Paper.BrownianSample × Paper.BrownianSample => g p.2) (P.prod P) := by
      refine ⟨hg.aemeasurable.comp_snd, ?_⟩
      change IsGaussian ((P.prod P).map (g ∘ Prod.snd))
      rw [← Measure.map_map hgm measurable_snd,
        measurePreserving_snd.map_eq]
      exact hg.isGaussian_map
    exact iIndepFun.hasGaussianLaw_fun_add hfp hgp (indepFun_prod₀ hf.aemeasurable hg.aemeasurable)
  have hm (q : Level) : (∫ p, U q p ∂P.prod P) = ∫ w, W q w ∂P := by
    unfold U W
    rw [integral_add ((hX.hasGaussianLaw_eval q).integrable.comp_fst P)
        ((hY.hasGaussianLaw_eval q).integrable.comp_snd P),
      integral_fun_fst, integral_fun_snd]
    simp only [probReal_univ, one_smul, X, Y, hP.integral_eval, add_zero]
  have hc (s t : Level) : ProbabilityTheory.covariance (U s) (U t) (P.prod P) =
      ProbabilityTheory.covariance (W s) (W t) P := by
    let f (q : Level) (p : Paper.BrownianSample × Paper.BrownianSample) := X q p.1
    let g (q : Level) (p : Paper.BrownianSample × Paper.BrownianSample) := Y q p.2
    have hf (q : Level) := (hX.hasGaussianLaw_eval q).memLp_two
    have hg (q : Level) := (hY.hasGaussianLaw_eval q).memLp_two
    change ProbabilityTheory.covariance (f s + g s) (f t + g t) (P.prod P) = _
    rw [covariance_add_left (hf s |>.comp_fst P) (hg s |>.comp_snd P)
      ((hf t |>.comp_fst P).add (hg t |>.comp_snd P)),
      covariance_add_right (hf s |>.comp_fst P) (hf t |>.comp_fst P) (hg t |>.comp_snd P),
      covariance_add_right (hg s |>.comp_snd P) (hf t |>.comp_fst P) (hg t |>.comp_snd P)]
    have hfg (a b : Level) :
        ProbabilityTheory.covariance (f a) (g b) (P.prod P) = 0 :=
      covariance_fst_snd_prod (hf a) (hg b)
    have hff := measurePreserving_fst.hasLaw.covariance_fun_comp
      (hf s).aemeasurable (hf t).aemeasurable (P := P.prod P)
    have hgg := measurePreserving_snd.hasLaw.covariance_fun_comp
      (hg s).aemeasurable (hg t).aemeasurable (P := P.prod P)
    change ProbabilityTheory.covariance (f s) (f t) (P.prod P) =
      ProbabilityTheory.covariance (X s) (X t) P at hff
    change ProbabilityTheory.covariance (g s) (g t) (P.prod P) =
      ProbabilityTheory.covariance (Y s) (Y t) P at hgg
    rw [hff, hgg, hfg, covariance_comm (g s) (f t), hfg, add_zero, zero_add]
    simp only [X, Y, W, hP.covariance_eval]
    change (min (A s) (A t) : ℝ≥0).val + (min (B s) (B t) : ℝ≥0).val =
      (min ((A + B) s) ((A + B) t) : ℝ≥0).val
    rcases le_total s t with h | h
    · rw [min_eq_left (hA h), min_eq_left (hB h),
        min_eq_left (show (A + B) s ≤ (A + B) t from add_le_add (hA h) (hB h))]
      rfl
    · rw [min_eq_right (hA h), min_eq_right (hB h),
        min_eq_right (show (A + B) t ≤ (A + B) s from add_le_add (hA h) (hB h))]
      rfl
  apply continuousRealPathMeasure_ext
  have hmeas : Measurable (fun w : Paper.BrownianSample × Paper.BrownianSample =>
      clockBrownianPath A w.1 + clockBrownianPath B w.2) :=
    ((measurable_clockBrownianPath A).comp measurable_fst).add
      ((measurable_clockBrownianPath B).comp measurable_snd)
  rw [Measure.map_map measurable_continuousRealPath_coe hmeas,
    Measure.map_map measurable_continuousRealPath_coe (measurable_clockBrownianPath (A + B))]
  refine gaussian_process_map_eq hU hW (fun q => ?_) (fun q => ?_) hm hc
  · exact ((Paper.measurable_canonicalBrownian _).comp measurable_fst).add
      ((Paper.measurable_canonicalBrownian _).comp measurable_snd)
  · exact Paper.measurable_canonicalBrownian _

open FiniteTerminalGenealogy

private def productRecordMeasure {E S : Type} [MeasurableSpace E] [MeasurableSpace S]
    (μ : ℕ → Measure E) (ν : Measure S) :
    {d : ℕ} → (T : FiniteTerminalGenealogy d) → Measure (Records E S T)
  | _, .leaf => ν
  | _, @FiniteTerminalGenealogy.advance d T => (μ d).prod (productRecordMeasure μ ν T)
  | _, .fork T U => (productRecordMeasure μ ν T).prod (productRecordMeasure μ ν U)

private theorem finite_productRecordMeasure {E S : Type} [MeasurableSpace E] [MeasurableSpace S]
    (μ : ℕ → Measure E) (ν : Measure S) [∀ d, IsFiniteMeasure (μ d)] [IsFiniteMeasure ν]
    {d : ℕ} (T : FiniteTerminalGenealogy d) : IsFiniteMeasure (productRecordMeasure μ ν T) := by
  induction T with
  | leaf => exact ‹IsFiniteMeasure ν›
  | @advance d T ih =>
    change IsFiniteMeasure ((μ d).prod (productRecordMeasure μ ν T))
    infer_instance
  | fork T U ihT ihU =>
    change IsFiniteMeasure ((productRecordMeasure μ ν T).prod (productRecordMeasure μ ν U))
    infer_instance

private theorem probability_productRecordMeasure {E S : Type} [MeasurableSpace E] [MeasurableSpace S]
    (μ : ℕ → Measure E) (ν : Measure S) [∀ d, IsProbabilityMeasure (μ d)] [IsProbabilityMeasure ν]
    {d : ℕ} (T : FiniteTerminalGenealogy d) : IsProbabilityMeasure (productRecordMeasure μ ν T) := by
  induction T with
  | leaf => exact ‹IsProbabilityMeasure ν›
  | @advance d T ih =>
    change IsProbabilityMeasure ((μ d).prod (productRecordMeasure μ ν T))
    infer_instance
  | fork T U ihT ihU =>
    change IsProbabilityMeasure ((productRecordMeasure μ ν T).prod (productRecordMeasure μ ν U))
    infer_instance

attribute [local instance] finite_productRecordMeasure probability_productRecordMeasure

private def mapRecord {E F S : Type} (f : ℕ → E → F) :
    {d : ℕ} → (T : FiniteTerminalGenealogy d) → Records E S T → Records F S T
  | _, .leaf => id
  | _, @FiniteTerminalGenealogy.advance d T => Prod.map (f d) (mapRecord f T)
  | _, .fork T U => Prod.map (mapRecord f T) (mapRecord f U)

private theorem measurable_mapRecord {E F S : Type} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace S] (f : ℕ → E → F) (hf : ∀ j, Measurable (f j))
    {d : ℕ} (T : FiniteTerminalGenealogy d) : Measurable (mapRecord (S := S) f T) := by
  induction T with
  | leaf => exact measurable_id
  | @advance d T ih => exact (hf d).prodMap ih
  | fork T U ihT ihU => exact ihT.prodMap ihU

private theorem map_productRecordMeasure {E F S : Type} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace S] (μ : ℕ → Measure E) (ν : Measure S)
    [∀ d, IsFiniteMeasure (μ d)] [IsFiniteMeasure ν]
    (f : ℕ → E → F) (hf : ∀ j, Measurable (f j)) {d : ℕ} (T : FiniteTerminalGenealogy d) :
    (productRecordMeasure μ ν T).map (mapRecord f T) =
      productRecordMeasure (fun j => (μ j).map (f j)) ν T := by
  induction T with
  | leaf => exact Measure.map_id
  | @advance d T ih =>
    simp only [productRecordMeasure, mapRecord, ← Measure.map_prod_map _ _ (hf d)
      (measurable_mapRecord f hf T), ih]
  | fork T U ihT ihU =>
    simp only [productRecordMeasure, mapRecord,
      ← Measure.map_prod_map _ _ (measurable_mapRecord f hf T) (measurable_mapRecord f hf U), ihT, ihU]

private def combineRecord {E F G S : Type} (f : ℕ → E × F → G) :
    {d : ℕ} → (T : FiniteTerminalGenealogy d) → Records E S T × Records F Unit T → Records G S T
  | _, .leaf => Prod.fst
  | _, @FiniteTerminalGenealogy.advance d T => fun p => (f d (p.1.1, p.2.1), combineRecord f T (p.1.2, p.2.2))
  | _, .fork T U => fun p => (combineRecord f T (p.1.1, p.2.1), combineRecord f U (p.1.2, p.2.2))

private theorem measurable_combineRecord {E F G S : Type} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace G] [MeasurableSpace S] (f : ℕ → E × F → G)
    (hf : ∀ j, Measurable (f j)) {d : ℕ} (T : FiniteTerminalGenealogy d) :
    Measurable (combineRecord (S := S) f T) := by
  induction T with
  | leaf => exact measurable_fst
  | @advance d T ih =>
    exact ((hf d).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      (ih.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  | fork T U ihT ihU =>
    exact (ihT.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      (ihU.comp (measurable_fst.snd.prodMk measurable_snd.snd))

private theorem map_combineRecord {E F G S : Type} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace G] [MeasurableSpace S]
    (μ : ℕ → Measure E) (ξ : ℕ → Measure F) (ν : Measure S)
    [∀ d, IsFiniteMeasure (μ d)] [∀ d, IsProbabilityMeasure (ξ d)] [IsFiniteMeasure ν]
    (f : ℕ → E × F → G) (hf : ∀ j, Measurable (f j))
    {d : ℕ} (T : FiniteTerminalGenealogy d) :
    ((productRecordMeasure μ ν T).prod (productRecordMeasure ξ (Measure.dirac ()) T)).map
        (combineRecord f T) = productRecordMeasure (fun d => ((μ d).prod (ξ d)).map (f d)) ν T := by
  induction T with
  | leaf =>
    change (ν.prod (Measure.dirac ())).map Prod.fst = ν
    exact measurePreserving_fst.map_eq
  | @advance d T ih =>
    let ρ := productRecordMeasure μ ν T
    let τ := productRecordMeasure ξ (Measure.dirac ()) T
    let g := combineRecord (S := S) f T
    have hg := measurable_combineRecord (S := S) f hf T
    have hshuffle := map_product_interchange (μ d) ρ (ξ d) τ
    change (((μ d).prod ρ).prod ((ξ d).prod τ)).map _ =
      (((μ d).prod (ξ d)).map (f d)).prod _
    rw [← ih, Measure.map_prod_map _ _ (hf d) hg, ← hshuffle,
      Measure.map_map ((hf d).prodMap hg) (by fun_prop)]
    rfl
  | fork T U ihT ihU =>
    let ρ := productRecordMeasure μ ν T
    let τ := productRecordMeasure μ ν U
    let α := productRecordMeasure ξ (Measure.dirac ()) T
    let β := productRecordMeasure ξ (Measure.dirac ()) U
    let g := combineRecord (S := S) f T
    let h := combineRecord (S := S) f U
    have hg := measurable_combineRecord (S := S) f hf T
    have hh := measurable_combineRecord (S := S) f hf U
    have hshuffle := map_product_interchange ρ τ α β
    let μ' (i : ℕ) := ((μ i).prod (ξ i)).map (f i)
    change ((ρ.prod τ).prod (α.prod β)).map _ =
      (productRecordMeasure μ' ν T).prod (productRecordMeasure μ' ν U)
    dsimp only [μ']
    rw [← ihT, ← ihU, Measure.map_prod_map _ _ hg hh,
      ← hshuffle, Measure.map_map (hg.prodMap hh) (by fun_prop)]
    rfl

private theorem map_coordinate_pairs {I E F G : Type} [Fintype I]
    [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    (μ : I → Measure E) (ν : I → Measure F) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (f : I → E × F → G) (hf : ∀ i, Measurable (f i)) :
    ((Measure.pi μ).prod (Measure.pi ν)).map
        (fun p i => f i (p.1 i, p.2 i)) =
      Measure.pi (fun i => ((μ i).prod (ν i)).map (f i)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow E F I
  have h := (measurePreserving_arrowProdEquivProdArrow E F I μ ν).symm e
  let g : (I → E × F) → (I → G) := fun p i => f i (p i)
  have hg : Measurable g := Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  change ((Measure.pi μ).prod (Measure.pi ν)).map (g ∘ e.symm) = _
  rw [← Measure.map_map hg e.symm.measurable, h.map_eq]
  exact Measure.pi_map_pi (fun i => (hf i).aemeasurable)

private theorem clockBrownianPath_map_scale (t : ℝ) (A : C(Level, ℝ≥0)) :
    Paper.canonicalBrownianMeasure.map (fun w => t • clockBrownianPath A w) =
      Paper.canonicalBrownianMeasure.map (clockBrownianPath ((t ^ 2).toNNReal • A)) := by
  by_cases ht : t = 0
  · subst t
    congr 1
    funext w
    ext q
    simp [clockBrownianPath]
  rw [clockBrownianPath_rescaling_law t ht]
  congr 1
  funext w
  ext q
  change t * Paper.canonicalBrownian (A q) w =
    t * Paper.canonicalBrownian ((t ^ 2).toNNReal * A q / (t ^ 2).toNNReal) w
  rw [mul_div_cancel_left₀ _ (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero ht)).ne']

private theorem clockBrownianPath_map_add_scale (A B : C(Level, ℝ≥0)) (t : ℝ)
    (hA : Monotone A) (hB : Monotone B) :
    (Paper.canonicalBrownianMeasure.prod Paper.canonicalBrownianMeasure).map
        (fun w => clockBrownianPath A w.1 + t • clockBrownianPath B w.2) =
      Paper.canonicalBrownianMeasure.map (clockBrownianPath (A + (t ^ 2).toNNReal • B)) := by
  let μ := Paper.canonicalBrownianMeasure
  let B' := (t ^ 2).toNNReal • B
  let f := clockBrownianPath A
  let g (w : Paper.BrownianSample) := t • clockBrownianPath B w
  let h := clockBrownianPath B'
  let addPath (p : C(Level, ℝ) × C(Level, ℝ)) := p.1 + p.2
  have hadd : Measurable addPath := measurable_fst.add measurable_snd
  have hf : Measurable f := measurable_clockBrownianPath _
  have hg : Measurable g := (measurable_clockBrownianPath B).const_smul t
  have hh : Measurable h := measurable_clockBrownianPath _
  change (μ.prod μ).map (addPath ∘ Prod.map f g) = _
  rw [← Measure.map_map hadd (hf.prodMap hg), ← Measure.map_prod_map _ _ hf hg,
    show μ.map g = μ.map h from clockBrownianPath_map_scale t B,
    Measure.map_prod_map _ _ hf hh, Measure.map_map hadd (hf.prodMap hh)]
  exact clockBrownianPath_map_add A B' hA
    (fun _ _ hj => mul_le_mul_of_nonneg_left (hB hj) (by positivity))

private abbrev PathFields (m : ℕ) := Fin m → C(Level, ℝ)

private def edgeClock {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (a b : Level) (i : Fin m) : C(Level, ℝ≥0) :=
  ⟨fun q => (R.clock i (max a (min b q)) - R.clock i a).toNNReal,
    continuous_real_toNNReal.comp (((hr.2.2.2 i).2.2.choose_spec.continuous.comp
      (continuous_const.max (continuous_const.min continuous_id))).sub continuous_const)⟩

private theorem monotone_edgeClock {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (a b : Level) (i : Fin m) : Monotone (edgeClock R hr a b i) := by
  intro x y hxy
  exact Real.toNNReal_mono (sub_le_sub_right ((hr.2.2.2 i).2.1
    (max_le_max_left _ (min_le_min_left _ hxy))) _)

private def edgeNoise {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (a b : Level) (w : VectorBrownianSample m) : PathFields m :=
  fun i => clockBrownianPath (edgeClock R hr a b i) (w i)

private theorem measurable_edgeNoise {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (a b : Level) : Measurable (edgeNoise R hr a b) := by
  exact Measurable.of_eval fun i =>
    (measurable_clockBrownianPath _).comp (measurable_pi_apply i)

private def edgeNoiseLaw {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) (a b : Level) :
    Measure (PathFields m) := (vectorBrownianMeasure m).map (edgeNoise R hr a b)

private instance edgeNoiseLaw_probability {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (a b : Level) : IsProbabilityMeasure (edgeNoiseLaw R hr a b) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_edgeNoise R hr a b).aemeasurable).mpr inferInstance

private theorem edgeNoiseLaw_eq_pi {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) (a b : Level) :
    edgeNoiseLaw R hr a b =
      Measure.pi (fun i => Paper.canonicalBrownianMeasure.map (clockBrownianPath (edgeClock R hr a b i))) := by
  unfold edgeNoiseLaw vectorBrownianMeasure
  exact Measure.pi_map_pi (fun i => (measurable_clockBrownianPath (edgeClock R hr a b i)).aemeasurable)

private theorem edgeNoiseLaw_map_add_scale {m : ℕ} (R S W : CascadeRow m)
    (hR : AdmissibleRow R) (hS : AdmissibleRow S) (hW : AdmissibleRow W) (t : ℝ)
    (hc : ∀ i q, S.clock i q = R.clock i q + t ^ 2 * W.clock i q) (a b : Level) :
    ((edgeNoiseLaw R hR a b).prod (edgeNoiseLaw W hW a b)).map
      (fun p => p.1 + t • p.2) = edgeNoiseLaw S hS a b := by
  simp only [edgeNoiseLaw_eq_pi]
  let A i := edgeClock R hR a b i
  let B i := edgeClock W hW a b i
  let μ i := Paper.canonicalBrownianMeasure.map (clockBrownianPath (A i))
  let ν i := Paper.canonicalBrownianMeasure.map (clockBrownianPath (B i))
  have (i : Fin m) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_clockBrownianPath _).aemeasurable).mpr inferInstance
  have (i : Fin m) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_clockBrownianPath _).aemeasurable).mpr inferInstance
  change ((Measure.pi μ).prod (Measure.pi ν)).map
    (fun p i => p.1 i + t • p.2 i) = _
  rw [map_coordinate_pairs μ ν (fun _ p => p.1 + t • p.2)
    (fun _ => measurable_fst.add (measurable_snd.const_smul t))]
  apply congrArg Measure.pi
  funext i
  let f := clockBrownianPath (A i)
  let g := clockBrownianPath (B i)
  let F (p : C(Level, ℝ) × C(Level, ℝ)) := p.1 + t • p.2
  have hF : Measurable F := measurable_fst.add (measurable_snd.const_smul t)
  have hf : Measurable f := measurable_clockBrownianPath _
  have hg : Measurable g := measurable_clockBrownianPath _
  change ((Paper.canonicalBrownianMeasure.map f).prod
    (Paper.canonicalBrownianMeasure.map g)).map F = _
  rw [Measure.map_prod_map _ _ hf hg, Measure.map_map hF (hf.prodMap hg)]
  rw [show F ∘ Prod.map f g = fun w => clockBrownianPath (A i) w.1 +
      t • clockBrownianPath (B i) w.2 from rfl,
    clockBrownianPath_map_add_scale _ _ _ (monotone_edgeClock R hR a b i) (monotone_edgeClock W hW a b i)]
  suffices hh : A i + (t ^ 2).toNNReal • B i = edgeClock S hS a b i by rw [hh]
  ext q
  let r := max a (min b q)
  have hra : a ≤ r := le_max_left _ _
  have hRr := sub_nonneg.mpr ((hR.2.2.2 i).2.1 hra)
  have hSr := sub_nonneg.mpr ((hS.2.2.2 i).2.1 hra)
  have hWr := sub_nonneg.mpr ((hW.2.2.2 i).2.1 hra)
  change (((R.clock i r - R.clock i a).toNNReal +
      (t ^ 2).toNNReal * (W.clock i r - W.clock i a).toNNReal : ℝ≥0) : ℝ) =
    ((S.clock i r - S.clock i a).toNNReal : ℝ)
  rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
    Real.coe_toNNReal _ hRr, Real.coe_toNNReal _ hSr, Real.coe_toNNReal _ hWr, hc i r, hc i a]
  ring

private def bondSample {m : ℕ} (R : CascadeRow m) (g : Couplings m) : Couplings m :=
  fun e => Real.sqrt (R.bondVar e) * g e + R.bondShift e

private theorem measurable_bondSample {m : ℕ} (R : CascadeRow m) : Measurable (bondSample R) :=
  Measurable.of_eval fun e => ((measurable_pi_apply e).const_mul _).add_const _

private def bondNoiseLaw {m : ℕ} (R : CascadeRow m) : Measure (Couplings m) :=
  (couplingLaw m).map (bondSample R)

private instance bondNoiseLaw_probability {m : ℕ} (R : CascadeRow m) :
    IsProbabilityMeasure (bondNoiseLaw R) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_bondSample R).aemeasurable).mpr inferInstance

private theorem bondNoiseLaw_eq_pi {m : ℕ} (R : CascadeRow m) (hR : ∀ e, 0 ≤ R.bondVar e) :
    bondNoiseLaw R = Measure.pi (fun e => gaussianReal (R.bondShift e) (R.bondVar e).toNNReal) := by
  unfold bondNoiseLaw bondSample
  change (Measure.pi (fun _ : Edge m => gaussianReal 0 1)).map _ = _
  rw [Measure.pi_map_pi (f := fun e (z : ℝ) => Real.sqrt (R.bondVar e) * z + R.bondShift e)
    (fun e => ((measurable_id.const_mul (Real.sqrt (R.bondVar e))).add_const _).aemeasurable)]
  apply congrArg Measure.pi
  funext e
  rw [show (fun z : ℝ => Real.sqrt (R.bondVar e) * z + R.bondShift e) =
      (fun y => y + R.bondShift e) ∘ (fun z => Real.sqrt (R.bondVar e) * z) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
  congr 1
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (hR e)]
  exact Real.sq_sqrt (hR e)

private theorem bondNoiseLaw_map_add_scale {m : ℕ} (R S W : CascadeRow m)
    (hR : ∀ e, 0 ≤ R.bondVar e) (hS : ∀ e, 0 ≤ S.bondVar e) (hW : ∀ e, 0 ≤ W.bondVar e)
    (t : ℝ) (hv : ∀ e, S.bondVar e = R.bondVar e + t ^ 2 * W.bondVar e)
    (hs : S.bondShift = R.bondShift) (hz : W.bondShift = 0) :
    ((bondNoiseLaw R).prod (bondNoiseLaw W)).map (fun p => p.1 + t • p.2) = bondNoiseLaw S := by
  simp only [bondNoiseLaw_eq_pi R hR, bondNoiseLaw_eq_pi S hS, bondNoiseLaw_eq_pi W hW, hs, hz, Pi.zero_apply]
  let μ e := gaussianReal (R.bondShift e) (R.bondVar e).toNNReal
  let ν e := gaussianReal 0 (W.bondVar e).toNNReal
  change ((Measure.pi μ).prod (Measure.pi ν)).map (fun p e => p.1 e + t * p.2 e) = _
  rw [map_coordinate_pairs μ ν (fun _ p => p.1 + t * p.2)
    (fun _ => measurable_fst.add (measurable_snd.const_mul t))]
  apply congrArg Measure.pi
  funext e
  have h₁ : HasLaw Prod.fst (μ e) ((μ e).prod (ν e)) := measurePreserving_fst.hasLaw
  have h₂ : HasLaw Prod.snd (ν e) ((μ e).prod (ν e)) := measurePreserving_snd.hasLaw
  have hi : IndepFun Prod.fst (fun p => t * p.2) ((μ e).prod (ν e)) :=
    indepFun_prod₀ aemeasurable_id (measurable_id.const_mul t).aemeasurable
  have h := gaussianReal_add_gaussianReal_of_indepFun hi h₁ (gaussianReal_const_mul h₂ t)
  change ((μ e).prod (ν e)).map (fun p => p.1 + t * p.2) = _
  change ((μ e).prod (ν e)).map (fun p => p.1 + t * p.2) = _ at h
  rw [h, mul_zero, add_zero]
  congr 1
  apply NNReal.coe_injective
  rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (hR e),
    Real.coe_toNNReal _ (hW e), Real.coe_toNNReal _ (hS e), hv]
  rfl

private abbrev PathRecord (m : ℕ) {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  Records (PathFields m) (Configuration m) T

private abbrev PathNoise (m : ℕ) {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  Records (PathFields m) Unit T

private def pathReference {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) :
    Measure (Couplings m × PathRecord m T) :=
  (bondNoiseLaw R).prod (productRecordMeasure (fun j => edgeNoiseLaw R hR (q (j + 1)) (q j)) Measure.count T)

private instance pathReference_finite {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) : IsFiniteMeasure (pathReference R hR q T) := by
  unfold pathReference
  infer_instance

private def pathReferenceMap {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) :
    Couplings m × TreeRecord m T → Couplings m × PathRecord m T :=
  Prod.map (bondSample R) (mapRecord (fun j => edgeNoise R hR (q (j + 1)) (q j)) T)

private theorem measurable_pathReferenceMap {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) :
    Measurable (pathReferenceMap R hR q T) :=
  (measurable_bondSample R).prodMap (measurable_mapRecord _ (fun _ => measurable_edgeNoise _ _ _ _) _)

private theorem map_pathReferenceMap {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) :
    ((couplingLaw m).prod (referenceContinuation m T)).map (pathReferenceMap R hR q T) =
      pathReference R hR q T := by
  have ht : referenceContinuation m T =
      productRecordMeasure (fun _ => vectorBrownianMeasure m) Measure.count T := by
    induction T with
    | leaf => rfl
    | fork T U ihT ihU => simp only [referenceContinuation, productRecordMeasure, ihT, ihU]
    | advance T ih => simp only [referenceContinuation, productRecordMeasure, ih]
  let _ := SKUpper.finite_referenceContinuation (m := m) T
  rw [pathReferenceMap, ← Measure.map_prod_map _ _ (measurable_bondSample R)
    (measurable_mapRecord _ (fun _ => measurable_edgeNoise _ _ _ _) _),
    ht, map_productRecordMeasure _ _ _ (fun _ => measurable_edgeNoise _ _ _ _)]
  rfl

private def perturbationReference {m d : ℕ} (W : CascadeRow m) (hW : AdmissibleRow W)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) : Measure (Couplings m × PathNoise m T) :=
  (bondNoiseLaw W).prod
    (productRecordMeasure (fun j => edgeNoiseLaw W hW (q (j + 1)) (q j)) (Measure.dirac ()) T)

private instance perturbationReference_probability {m d : ℕ} (W : CascadeRow m) (hW : AdmissibleRow W)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) :
    IsProbabilityMeasure (perturbationReference W hW q T) := by
  unfold perturbationReference
  infer_instance

private def addPathRecord {m d : ℕ} (T : FiniteTerminalGenealogy d) (t : ℝ) :
    (Couplings m × PathRecord m T) × (Couplings m × PathNoise m T) → Couplings m × PathRecord m T :=
  fun p => (p.1.1 + t • p.2.1, combineRecord (fun _ r => r.1 + t • r.2) T (p.1.2, p.2.2))

private theorem measurable_addPathRecord {m d : ℕ} (T : FiniteTerminalGenealogy d) (t : ℝ) :
    Measurable (addPathRecord (m := m) T t) :=
  (measurable_fst.fst.add (measurable_snd.fst.const_smul t)).prodMk
    ((measurable_combineRecord _ (fun _ => measurable_fst.add (measurable_snd.const_smul t)) _).comp
      (measurable_fst.snd.prodMk measurable_snd.snd))

private theorem addPathRecord_map {m d : ℕ} (R S W : CascadeRow m)
    (hR : AdmissibleRow R) (hS : AdmissibleRow S) (hW : AdmissibleRow W)
    (t : ℝ) (q : ℕ → Level) (T : FiniteTerminalGenealogy d)
    (hc : ∀ i q, S.clock i q = R.clock i q + t ^ 2 * W.clock i q)
    (hv : ∀ e, S.bondVar e = R.bondVar e + t ^ 2 * W.bondVar e)
    (hs : S.bondShift = R.bondShift) (hz : W.bondShift = 0) :
    ((pathReference R hR q T).prod (perturbationReference W hW q T)).map (addPathRecord T t) =
      pathReference S hS q T := by
  let μ (Q : CascadeRow m) (hQ : AdmissibleRow Q) j := edgeNoiseLaw Q hQ (q (j + 1)) (q j)
  let σ : Measure (Configuration m) := Measure.count
  let f : Couplings m × Couplings m → Couplings m := fun p => p.1 + t • p.2
  let g : (PathFields m × PathFields m) → PathFields m := fun p => p.1 + t • p.2
  have hf : Measurable f := measurable_fst.add (measurable_snd.const_smul t)
  have hg : Measurable g := measurable_fst.add (measurable_snd.const_smul t)
  have ht := measurable_combineRecord (S := Configuration m) _ (fun _ => hg) T
  have he := map_combineRecord (μ R hR) (μ W hW) σ _ (fun _ => hg) T
  have hcell (j : ℕ) : ((μ R hR j).prod (μ W hW j)).map g = μ S hS j :=
    edgeNoiseLaw_map_add_scale R S W hR hS hW t hc _ _
  simp_rw [hcell] at he
  have hρ := bondNoiseLaw_map_add_scale R S W hR.2.2.1 hS.2.2.1 hW.2.2.1 t hv hs hz
  have hshuffle := map_product_interchange (bondNoiseLaw R) (productRecordMeasure (μ R hR) σ T)
    (bondNoiseLaw W) (productRecordMeasure (μ W hW) (Measure.dirac ()) T)
  change _ = (bondNoiseLaw S).prod (productRecordMeasure (μ S hS) σ T)
  rw [← hρ, ← he, Measure.map_prod_map _ _ hf ht, ← hshuffle,
    Measure.map_map (hf.prodMap ht) (by fun_prop)]
  rfl

private def unitBond {m : ℕ} (R : CascadeRow m) : CascadeRow m :=
  { R with bondVar := fun _ => 1, bondShift := 0 }

private theorem admissible_unitBond {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) :
    AdmissibleRow (unitBond R) :=
  ⟨hr.1, hr.2.1, fun _ => zero_le_one, hr.2.2.2⟩

private theorem energy_unitBond {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :
    rowEnergy (unitBond R) (bondSample R g) x = rowEnergy R g x := by
  funext σ
  simp only [rowEnergy, unitBond, Real.sqrt_one, one_mul, Pi.zero_apply, add_zero, bondSample]

private theorem potential_unitBond {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) :
    rowPotential (unitBond R) (bondSample R g) a x = rowPotential R g a x := by
  have hgrid (n j : ℕ) (y : Fin m → ℝ) :
      gridPotential (unitBond R) (bondSample R g) a n j y = gridPotential R g a n j y := by
    induction j generalizing y with
    | zero => simp only [gridPotential, energy_unitBond]
    | succ j ih =>
      have he {s t : Level} (w : VectorBrownianSample m) :
          edgeField (unitBond R) s y w t = edgeField R s y w t := rfl
      simp only [gridPotential, show (unitBond R).μ = R.μ from rfl, he, ih]
  simp only [rowPotential, hgrid]

private def fieldPath {m : ℕ} (x : Fin m → ℝ) (p : PathFields m) : RetainedRowPath m :=
  ⟨fun q i => x i + p i q, continuous_pi (fun i => continuous_const.add (p i).continuous)⟩

private theorem measurable_fieldPath {m : ℕ} :
    Measurable (fun p : (Fin m → ℝ) × PathFields m => fieldPath p.1 p.2) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro q
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp measurable_fst).add
    ((ContinuousMap.measurable_eval q).comp ((measurable_pi_apply i).comp measurable_snd))

private theorem potential_one_eq_logPartition {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (x : Fin m → ℝ) :
    rowPotential R g 1 x = Real.log (∑ σ, Real.exp (rowEnergy R g x σ)) := by
  have hgrid (n j : ℕ) (y : Fin m → ℝ) :
      gridPotential R g 1 n j y = Real.log (∑ σ, Real.exp (rowEnergy R g y σ)) := by
    rw [gridPotential_eq_markedGridPotential]
    have hq : rowGridLevel (1 : Level) n = fun _ => (1 : Level) := by
      funext l
      simp [rowGridLevel]
    rw [hq, markedGridPotential_eq_finiteStateGaussianTerminalCascade]
    simp only [rowGaussianInput_self]
    induction j with
    | zero => simp [finiteStateGaussianTerminalCascade, finiteStateGaussianCascade,
        SpinGlass.AT.gtStateLogPartition, SpinGlass.AT.gtStatePartition, rowEnergy]
    | succ j ih =>
      change finiteStateGaussianStep _ 0 _ _ = _
      rw [finiteStateGaussianStep_zero_input]
      exact ih
  exact tendsto_nhds_unique (SKUpper.tendsto_gridPotential R hr g 1 x)
    (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => (hgrid _ _ _).symm))

set_option maxHeartbeats 800000 in
private theorem measurable_action {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) (a b : Level) :
    Measurable (fun z : Couplings m × RetainedRowPath m => retainedPathLogDensity R z.1 a b z.2) := by
  let U (z : (Couplings m × RetainedRowPath m) × Level) := rowPotential R z.1.1 z.2 (z.1.2 z.2)
  have he : Measurable (fun z : RetainedRowPath m × Level => z.1 z.2) :=
    continuous_eval.measurable
  have hm : Measurable (fun z : (Couplings m × RetainedRowPath m) × Level =>
      (z.1.1, z.2, z.1.2 z.2)) :=
    measurable_fst.fst.prodMk (measurable_snd.prodMk
      (he.comp (measurable_fst.snd.prodMk measurable_snd)))
  have hU : Measurable U := (SKUpper.measurable_rowPotential R hr).comp hm
  unfold retainedPathLogDensity
  by_cases h : a = b
  · simpa only [ite_eq_left h] using (measurable_const (a := (0 : ℝ)))
  simp only [ite_eq_right h]
  have hb : Measurable (fun z : Couplings m × RetainedRowPath m => U (z,b)) :=
    hU.comp (measurable_id.prodMk measurable_const)
  have ha : Measurable (fun z : Couplings m × RetainedRowPath m => U (z,a)) :=
    hU.comp (measurable_id.prodMk measurable_const)
  exact ((hb.const_mul _).sub (ha.const_mul _)).sub
    (hU.stronglyMeasurable.integral_prod_right' (ν :=
      (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b))).measurable

private def pathTreeLog {m : ℕ} (R : CascadeRow m) (b : Couplings m) (q : ℕ → Level) :
    {d : ℕ} → (T : FiniteTerminalGenealogy d) → (Fin m → ℝ) → PathRecord m T → ℝ
  | _, .leaf => fun x σ => rowEnergy (unitBond R) b x σ - rowPotential (unitBond R) b 1 x
  | _, @FiniteTerminalGenealogy.advance d T => fun x z =>
      let X := fieldPath x z.1
      retainedPathLogDensity (unitBond R) b (q (d + 1)) (q d) X +
        pathTreeLog R b q T (X (q d)) z.2
  | _, .fork T U => fun x z => pathTreeLog R b q T x z.1 + pathTreeLog R b q U x z.2

set_option maxHeartbeats 800000 in
private theorem measurable_pathTreeLog {m d : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) :
    Measurable (fun z : Couplings m × (Fin m → ℝ) × PathRecord m T => pathTreeLog R z.1 q T z.2.1 z.2.2) := by
  let U := unitBond R
  have hu : AdmissibleRow U := admissible_unitBond R hr
  induction T with
  | leaf =>
    change Measurable (fun z : Couplings m × (Fin m → ℝ) × Configuration m =>
      rowEnergy U z.1 z.2.1 z.2.2 - rowPotential U z.1 1 z.2.1)
    apply Measurable.sub
    · exact (SKUpper.measurable_rowEnergy_joint U).comp
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
    · have hm : Measurable (fun z : Couplings m × (Fin m → ℝ) × Configuration m =>
          (z.1, (1 : Level), z.2.1)) :=
        measurable_fst.prodMk (measurable_const.prodMk measurable_snd.fst)
      exact (SKUpper.measurable_rowPotential U hu).comp hm
  | @advance d T ih =>
    let e := fun z : Couplings m × (Fin m → ℝ) × PathRecord m T.advance =>
      fieldPath z.2.1 z.2.2.1
    have he : Measurable e := measurable_fieldPath.comp (measurable_snd.fst.prodMk measurable_snd.snd.fst)
    change Measurable (fun z : Couplings m × (Fin m → ℝ) × PathRecord m T.advance =>
      retainedPathLogDensity U z.1 (q (d + 1)) (q d) (e z) + pathTreeLog R z.1 q T (e z (q d)) z.2.2.2)
    exact ((measurable_action U hu _ _).comp (measurable_fst.prodMk he)).add
      (ih.comp (measurable_fst.prodMk
        (((ContinuousMap.measurable_eval (q d)).comp he).prodMk measurable_snd.snd.snd)))
  | fork T V ihT ihV =>
    exact (ihT.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))).add
      (ihV.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)))

private def pathLogWeight {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (z : Couplings m × PathRecord m T) : ℝ :=
  R.s * rowPotential (unitBond R) z.1 0 0 + pathTreeLog R z.1 q T 0 z.2

set_option maxHeartbeats 800000 in
private theorem measurable_pathLogWeight {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) : Measurable (pathLogWeight R q T) := by
  unfold pathLogWeight
  have hm : Measurable (fun z : Couplings m × PathRecord m T => (z.1, (0 : Level), (0 : Fin m → ℝ))) :=
    measurable_fst.prodMk measurable_const
  exact (((SKUpper.measurable_rowPotential _ (admissible_unitBond R hR)).comp hm).const_mul _).add
    ((measurable_pathTreeLog R hR q T).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))

private theorem exp_pathTreeLog {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d)
    (x : Fin m → ℝ) (z : Records (VectorBrownianSample m) (Configuration m) T) :
    Real.exp (pathTreeLog R (bondSample R g) q T x
      (mapRecord (fun j => edgeNoise R hR (q (j+1)) (q j)) T z)) =
      SKUpper.rowTreeWeight R g q T x z := by
  induction T generalizing x with
  | leaf =>
    change Real.exp (rowEnergy (unitBond R) (bondSample R g) x z -
      rowPotential (unitBond R) (bondSample R g) 1 x) = rowGibbsWeight R g x z
    rw [energy_unitBond, potential_unitBond, potential_one_eq_logPartition R hR,
      Real.exp_sub, Real.exp_log (SKUpper.rowPartition_pos R g x)]
    rfl
  | fork T U ihT ihU =>
    simp only [pathTreeLog, mapRecord, Prod.map_fst, Prod.map_snd, Real.exp_add,
      SKUpper.rowTreeWeight, ihT, ihU]
  | @advance d T ih =>
    let a := q (d+1)
    let b := q d
    let X := fieldPath x (edgeNoise R hR a b z.1)
    have hab : a ≤ b := hq (Nat.le_succ d)
    have hfield (r : Level) (hr : r ∈ Icc a b) : X r = edgeField R a x z.1 r := by
      change observedSegment R a b x z.1 r = _
      simp only [observedSegment, min_eq_right hr.2, max_eq_right hr.1]
    have ha : X a = x := (hfield _ ⟨le_rfl, hab⟩).trans (by ext i; simp [edgeField])
    have hb := hfield b ⟨hab, le_rfl⟩
    have hi : (∫ r in Ioo a b, rowPotential R g r (X r)
        ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
        ∫ r in Ioo a b, rowPotential R g r (edgeField R a x z.1 r)
          ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s :=
      setIntegral_congr_fun measurableSet_Ioo fun r hr =>
        congrArg (rowPotential R g r) (hfield r (Ioo_subset_Icc_self hr))
    change Real.exp (retainedPathLogDensity (unitBond R) (bondSample R g) a b X +
      pathTreeLog R (bondSample R g) q T (X b)
        (mapRecord (fun j => edgeNoise R hR (q (j+1)) (q j)) T z.2)) =
      Real.exp (SKUpper.edgeLogWeight R g a b x z.1) *
        SKUpper.rowTreeWeight R g q T (edgeField R a x z.1 b) z.2
    rw [Real.exp_add, ih, hb]
    simp only [retainedPathLogDensity, SKUpper.edgeLogWeight, potential_unitBond,
      show (unitBond R).μ = R.μ from rfl, show (unitBond R).s = R.s from rfl, ha, hb, hi]

private theorem exp_pathLogWeight {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d)
    (z : Couplings m × Records (VectorBrownianSample m) (Configuration m) T) :
    Real.exp (pathLogWeight R q T (pathReferenceMap R hR q T z)) =
      rootNormalizer R * (SKUpper.oldWeight R z.1 * SKUpper.rowTreeWeight R z.1 q T 0 z.2) := by
  change Real.exp (R.s * rowPotential (unitBond R) (bondSample R z.1) 0 0 +
    pathTreeLog R (bondSample R z.1) q T 0
      (mapRecord (fun j => edgeNoise R hR (q (j+1)) (q j)) T z.2)) = _
  rw [Real.exp_add, exp_pathTreeLog R hR _ _ hq, potential_unitBond, SKUpper.oldWeight]
  field_simp [(rowRoot_integrable_of_admissible R hR).1.2.ne']

private theorem path_weight_integral {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d)
    (F : PathRecord m T → ℝ) (hF : Measurable F) :
    (∫ z, Real.exp (pathLogWeight R q T z) * F z.2 ∂pathReference R hR q T) =
      rootNormalizer R * ∫ z, F (pathReferenceMap R hR q T z).2 ∂rawLaw R q T := by
  let f := fun z => Real.exp (pathLogWeight R q T z) * F z.2
  have hf : Measurable f := (measurable_pathLogWeight R hR q T).exp.mul (hF.comp measurable_snd)
  rw [← map_pathReferenceMap R hR q T, integral_map
    (measurable_pathReferenceMap R hR q T).aemeasurable hf.aestronglyMeasurable]
  simp only [f, exp_pathLogWeight R hR q hq, mul_assoc, integral_const_mul]
  congr 1
  rw [SKUpper.rawLaw_eq_density R hR]
  let g := fun z : Couplings m × Records (VectorBrownianSample m) (Configuration m) T =>
    SKUpper.oldWeight R z.1 * SKUpper.rowTreeWeight R z.1 q T 0 z.2
  have hg : Measurable g := ((SKUpper.measurable_oldWeight R hR).comp measurable_fst).mul
    (SKUpper.measurable_rowTreeWeight R hR q T measurable_fst measurable_const measurable_snd)
  rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal (by simp)]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (mul_nonneg (SKUpper.oldWeight_nonneg R hR z.1)
    (SKUpper.rowTreeWeight_nonneg R z.1 q T 0 z.2)), smul_eq_mul, mul_assoc]

private theorem integrable_path_weight {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (hq : Antitone q)
    (h₁ : q 0 = 1) (h₀ : q d = 0) :
    Integrable (fun z => Real.exp (pathLogWeight R q T z)) (pathReference R hR q T) := by
  let f := fun z => Real.exp (pathLogWeight R q T z)
  have hf : Measurable f := (measurable_pathLogWeight R hR q T).exp
  have h := (normalizedRowLawsV3.1 _ _ hR).2.2.2.2.2.2.2 d q T h₁ hq h₀
  have hI : Integrable (fun _ => (1 : ℝ)) (rawLaw R q T) := integrable_const _
  rw [SKUpper.rawLaw_eq_density R hR] at hI
  let g := fun z : Couplings m × Records (VectorBrownianSample m) (Configuration m) T =>
    SKUpper.oldWeight R z.1 * SKUpper.rowTreeWeight R z.1 q T 0 z.2
  have hg : Measurable g := ((SKUpper.measurable_oldWeight R hR).comp measurable_fst).mul
    (SKUpper.measurable_rowTreeWeight R hR q T measurable_fst measurable_const measurable_snd)
  rw [integrable_withDensity_iff_integrable_smul' hg.ennreal_ofReal (by simp)] at hI
  have hI' := hI.const_mul (rootNormalizer R)
  rw [← map_pathReferenceMap R hR q T, integrable_map_measure hf.aestronglyMeasurable
    (measurable_pathReferenceMap R hR q T).aemeasurable]
  apply hI'.congr
  exact .of_forall fun z => by
    simp only [g, Function.comp_apply, ENNReal.toReal_ofReal (mul_nonneg
      (SKUpper.oldWeight_nonneg R hR z.1) (SKUpper.rowTreeWeight_nonneg R z.1 q T 0 z.2)),
      smul_eq_mul, mul_one, f, exp_pathLogWeight R hR q hq]

private theorem integral_path_weight {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (hq : Antitone q)
    (h₁ : q 0 = 1) (h₀ : q d = 0) :
    (∫ z, Real.exp (pathLogWeight R q T z) ∂pathReference R hR q T) = rootNormalizer R := by
  have h := (normalizedRowLawsV3.1 _ _ hR).2.2.2.2.2.2.2 d q T h₁ hq h₀
  simpa using path_weight_integral R hR q hq T (fun _ => 1) measurable_const

private theorem spinAt_mapRecord {E F S : Type} (f : ℕ → E → F) {d : ℕ}
    (T : FiniteTerminalGenealogy d) (l : ObservationLeaf T) (r : Records E S T) :
    spinAt (E := F) l (mapRecord f T r) = spinAt (E := E) l r := by
  induction T with
  | leaf => rfl
  | advance T ih => exact ih l r.2
  | fork T U ihT ihU => cases l with
    | inl i => exact ihT i r.1
    | inr i => exact ihU i r.2

private theorem spinAt_combineRecord {E F G S : Type} (f : ℕ → E × F → G) {d : ℕ}
    (T : FiniteTerminalGenealogy d) (l : ObservationLeaf T) (r : Records E S T) (w : Records F Unit T) :
    spinAt (E := G) l (combineRecord f T (r,w)) = spinAt (E := E) l r := by
  induction T with
  | leaf => rfl
  | advance T ih => exact ih l r.2 w.2
  | fork T U ihT ihU => cases l with
    | inl i => exact ihT i r.1 w.1
    | inr i => exact ihU i r.2 w.2

private def stateEnergy {m : ℕ} (R : CascadeRow m) :
    Couplings m × (Fin m → ℝ) →L[ℝ] FiniteStateField (Configuration m) :=
  (SKUpper.rowBondLinear (unitBond R)).comp (ContinuousLinearMap.fst ℝ _ _) +
    (SKUpper.rowFieldEnergy m).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem stateEnergy_apply {m : ℕ} (R : CascadeRow m)
    (z : Couplings m × (Fin m → ℝ)) (σ : Configuration m) :
    stateEnergy R z σ = rowEnergy (unitBond R) z.1 z.2 σ := by
  change SKUpper.rowBondLinear (unitBond R) z.1 σ + SKUpper.rowFieldEnergy m z.2 σ = _
  rw [SKUpper.rowEnergy_eq_add, SKUpper.rowBondLinear_add]
  simp [rowEnergy, unitBond, add_comm]

private theorem gridPotential_as_energy {m : ℕ} (R : CascadeRow m) (q : Level)
    (n j : ℕ) (z : Couplings m × (Fin m → ℝ)) :
    gridPotential (unitBond R) z.1 q n j z.2 =
      finiteStateGaussianTerminalCascade (0 : Configuration m → ℝ)
        (fun l => Paper.parisiCDF R.μ (SKUpper.dyadicLevel q n (l + 1)))
        (fun l => rowGaussianInput R (SKUpper.dyadicLevel q n (l + 1))
          (SKUpper.dyadicLevel q n l)) j (stateEnergy R z) := by
  rw [gridPotential_eq_markedGridPotential, markedGridPotential_eq_finiteStateGaussianTerminalCascade]
  have he : rowEnergy (unitBond R) z.1 0 =
      fun σ => (0 : Configuration m → ℝ) σ + SKUpper.rowBondLinear (unitBond R) z.1 σ := by
    funext σ
    rw [SKUpper.rowBondLinear_add]
    simp [rowEnergy, unitBond]
  rw [he, finiteStateGaussianTerminalCascade_terminal_add]
  congr 1
  ext σ
  rw [stateEnergy_apply, SKUpper.rowEnergy_eq_add, SKUpper.rowBondLinear_add]
  change rowGaussianEnergy m (WithLp.toLp 2 z.2) σ + SKUpper.rowBondLinear (unitBond R) z.1 σ =
    SKUpper.rowFieldEnergy m z.2 σ +
      (rowEnergy (unitBond R) 0 0 σ + SKUpper.rowBondLinear (unitBond R) z.1 σ)
  simp [rowGaussianEnergy, rowEnergy, unitBond, SKUpper.rowFieldEnergy_apply]

private theorem potential_energy_bounds {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (q : Level) (z v : Couplings m × (Fin m → ℝ)) :
    let U := fun w : Couplings m × (Fin m → ℝ) => rowPotential (unitBond R) w.1 q w.2
    |U (z+v) - U z| ≤ ‖stateEnergy R v‖ ∧
      |U (z+v) + U (z-v) - 2 * U z| ≤ 2 * ‖stateEnergy R v‖ ^ 2 := by
  let h (w : Couplings m × (Fin m → ℝ)) :=
    SKUpper.tendsto_gridPotential _ (admissible_unitBond R hr) w.1 q w.2
  let a (n : ℕ) (l : ℕ) := Paper.parisiCDF R.μ (SKUpper.dyadicLevel q (2 ^ n) (l + 1))
  let L (n : ℕ) (l : ℕ) := rowGaussianInput R (SKUpper.dyadicLevel q (2 ^ n) (l + 1))
    (SKUpper.dyadicLevel q (2 ^ n) l)
  let F (n : ℕ) := finiteStateGaussianTerminalCascade (0 : Configuration m → ℝ) (a n) (L n) (2 ^ n)
  have ha (n j : ℕ) : 0 ≤ a n j := Paper.parisiCDF_nonneg _ _
  dsimp only
  constructor
  · apply le_of_tendsto (((h (z+v)).sub (h z)).abs)
    apply Filter.Eventually.of_forall
    intro n
    simp only [gridPotential_as_energy, map_add]
    simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul, add_sub_cancel_left] using
      (finiteStateGaussianTerminalCascade_lipschitz _ _ (ha n) _ _ :
        LipschitzWith 1 (F n)).norm_sub_le (stateEnergy R z + stateEnergy R v) (stateEnergy R z)
  · apply le_of_tendsto ((((h (z+v)).add (h (z-v))).sub ((h z).const_mul 2)).abs)
    apply Filter.Eventually.of_forall
    intro n
    simp only [gridPotential_as_energy, map_add, map_sub]
    apply symmetric_second_difference_le (f := F n)
    · exact (contDiff_two_finiteStateGaussianTerminalCascade _ _ (ha n) _ _).differentiable (by norm_num)
    · apply lipschitzWith_of_nnnorm_fderiv_le
        ((contDiff_two_finiteStateGaussianTerminalCascade _ _ (ha n) _ _).fderiv_right
          (m := 1) (by norm_num)).differentiable_one
      intro Y
      apply NNReal.coe_le_coe.mp
      rw [coe_nnnorm, NNReal.coe_one, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact norm_finiteStateCascade_secondJet_le_one _ _ (ha n)
        (Paper.parisiCDF_le_one _ _) (fun _ _ hl => Paper.parisiCDF_monotone _
          (SKUpper.dyadicLevel_antitone q _ (Nat.succ_le_succ hl))) _ _ Y

private def edgeAction {m : ℕ} (R : CascadeRow m) (a b : Level) : C(Level, ℝ) →ₗ[ℝ] ℝ := by
  let ν := (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b)
  have hi (F : C(Level, ℝ)) : Integrable F ν :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine
    { toFun := fun F => if a = b then 0 else
        (R.μ : Measure Level).real (Iio b) * F b - Paper.parisiCDF R.μ a * F a -
        ∫ q, F q ∂ν
      map_add' := ?_
      map_smul' := ?_ }
  · intro F G
    by_cases hab : a = b
    · simp only [ite_eq_left hab, add_zero]
    · simp only [ite_eq_right hab, ContinuousMap.add_apply, integral_add (hi F) (hi G)]
      ring
  · intro c F
    by_cases hab : a = b
    · simp [hab]
    · simp only [ite_eq_right hab, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul,
        integral_const_mul]
      ring

private theorem edgeAction_le {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (a b : Level) (F : C(Level, ℝ)) (C : ℝ) (hC : 0 ≤ C) (hF : ∀ q, |F q| ≤ C) :
    |edgeAction R a b F| ≤ 3 * C := by
  by_cases hab : a = b
  · simpa only [edgeAction, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left hab, abs_zero] using
      mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hC
  let μ := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  have hm : μ.real (Ioo a b) ≤ 1 := by
    apply (measureReal_mono (subset_univ _)).trans
    rw [Measure.real, show μ univ = ENNReal.ofReal (1-R.s) from
      QuantitativeFollowup.parisiFreeMeasure_univ _ _, ENNReal.toReal_ofReal (sub_nonneg.mpr hr.1.2.le)]
    linarith only [hr.1.1.le]
  have hi : |∫ q in Ioo a b, F q ∂μ| ≤ C := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le_const (C := C)
      (.of_forall fun q => by rw [Real.norm_eq_abs]; exact hF q)).trans
    rw [Measure.real, Measure.restrict_apply_univ]
    simpa only [mul_one, Measure.real] using mul_le_mul_of_nonneg_left hm hC
  have hb : |(R.μ : Measure Level).real (Iio b) * F b| ≤ C := by
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)).trans (hF b)
  have ha : |Paper.parisiCDF R.μ a * F a| ≤ C := by
    rw [abs_mul, abs_of_nonneg (Paper.parisiCDF_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one _ _)).trans (hF a)
  change |(if a = b then 0 else _)| ≤ _
  rw [ite_eq_right hab]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hb ha)) hi) |>.trans_eq (by ring)

private def pathPotential {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (b : Couplings m) (X : RetainedRowPath m) : C(Level, ℝ) :=
  ⟨fun q => rowPotential R b q (X q),
    (rowPotentialJointContinuity m R hR b).comp (continuous_id.prodMk X.continuous)⟩

private theorem fieldPath_add {m : ℕ} (x y : Fin m → ℝ) (p r : PathFields m) (t : ℝ) :
    fieldPath (x + t • y) (p + t • r) = fieldPath x p + t • fieldPath y r := by
  ext q i
  change (x i + t * y i) + (p i q + t * r i q) = (x i + p i q) + t * (y i + r i q)
  ring

private theorem fieldPath_le {m : ℕ} (x : Fin m → ℝ) (p : PathFields m) (q : Level) :
    ‖fieldPath x p q‖ ≤ ‖x‖ + ‖p‖ := by
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro i
  exact (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm _ _)
    (((p i).norm_coe_le_norm q).trans (norm_le_pi_norm _ _)))

private theorem potential_energy_norm_le {m : ℕ} (R : CascadeRow m)
    (b : Couplings m) (x : Fin m → ℝ) :
    ‖stateEnergy R (b,x)‖ ≤ ‖stateEnergy R‖ * (‖b‖ + ‖x‖) := by
  apply ((stateEnergy R).le_opNorm (b,x)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

private theorem energy_shift_norm_le {m : ℕ} (R : CascadeRow m)
    (b u : Couplings m) (x v : Fin m → ℝ) (σ : Configuration m) (t : ℝ) :
    |rowEnergy (unitBond R) (b+t • u) (x+t • v) σ - rowEnergy (unitBond R) b x σ| ≤
      |t| * ‖stateEnergy R (u,v)‖ := by
  have he : stateEnergy R ((b+t • u),(x+t • v)) =
      stateEnergy R (b,x) + t • stateEnergy R (u,v) := by
    change stateEnergy R ((b,x) + t • (u,v)) = _
    simp only [map_add, map_smul]
  rw [← stateEnergy_apply R (b+t • u,x+t • v) σ, ← stateEnergy_apply R (b,x) σ, he, PiLp.add_apply,
    add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _) (abs_nonneg _)

private theorem energy_shift_center {m : ℕ} (R : CascadeRow m)
    (b u : Couplings m) (x v : Fin m → ℝ) (σ : Configuration m) (t : ℝ) :
    rowEnergy (unitBond R) (b+t • u) (x+t • v) σ +
      rowEnergy (unitBond R) (b+(-t) • u) (x+(-t) • v) σ -
        2 * rowEnergy (unitBond R) b x σ = 0 := by
  have he (r : ℝ) : rowEnergy (unitBond R) (b+r • u) (x+r • v) σ =
      stateEnergy R (b,x) σ + r * stateEnergy R (u,v) σ := by
    rw [← stateEnergy_apply R (b+r • u,x+r • v) σ]
    change stateEnergy R ((b,x) + r • (u,v)) σ = _
    rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [he, he, ← stateEnergy_apply R (b,x)]
  ring

private theorem potential_shift_bounds {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (b u : Couplings m) (x v : Fin m → ℝ) (q : Level) (t : ℝ)
    (M : ℝ) (hM : ‖stateEnergy R (u,v)‖ ≤ M) :
    |rowPotential (unitBond R) (b+t • u) q (x+t • v) - rowPotential (unitBond R) b q x| ≤ |t| * M ∧
    |rowPotential (unitBond R) (b+t • u) q (x+t • v) +
      rowPotential (unitBond R) (b+(-t) • u) q (x+(-t) • v) -
      2 * rowPotential (unitBond R) b q x| ≤ 2 * (|t| * M) ^ 2 := by
  obtain ⟨h₁, h₂⟩ := potential_energy_bounds R hR q (b,x) (t • (u,v))
  simp only [map_smul, norm_smul, Real.norm_eq_abs] at h₁ h₂
  have h := mul_le_mul_of_nonneg_left hM (abs_nonneg t)
  exact ⟨h₁.trans h, (by simpa only [sub_eq_add_neg, ← neg_smul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd] using h₂ :
    _ ≤ 2 * (|t| * ‖stateEnergy R (u,v)‖) ^ 2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by norm_num))⟩

private theorem edge_shift_bounds {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (b u : Couplings m) (x v : Fin m → ℝ) (p w : PathFields m)
    (a d : Level) (t : ℝ) (B : ℝ) (hB : ‖u‖ + ‖v‖ + ‖w‖ ≤ B) :
    let logE := fun s => retainedPathLogDensity (unitBond R) (b+s • u) a d
      (fieldPath (x+s • v) (p+s • w))
    let M := ‖stateEnergy R‖ * B
    |logE t - logE 0| ≤ 3 * (|t| * M) ∧
      |logE t + logE (-t) - 2 * logE 0| ≤ 6 * (|t| * M) ^ 2 := by
  let Q := unitBond R
  have hQ : AdmissibleRow Q := admissible_unitBond R hR
  let A := edgeAction Q a d
  let U (s : ℝ) := pathPotential Q hQ (b+s • u) (fieldPath (x+s • v) (p+s • w))
  let M := ‖stateEnergy R‖ * B
  have hM : 0 ≤ M := by dsimp [M]; positivity [le_trans (by positivity : 0 ≤ ‖u‖ + ‖v‖ + ‖w‖) hB]
  have hU (q : Level) :
      |(U t - U 0) q| ≤ |t| * M ∧
        |(U t + U (-t) - (2 : ℝ) • U 0) q| ≤ 2 * (|t| * M)^2 := by
    have hN : ‖stateEnergy R (u,fieldPath v w q)‖ ≤ M := by
      apply (potential_energy_norm_le R _ _).trans
      exact mul_le_mul_of_nonneg_left
        ((add_le_add le_rfl (fieldPath_le v w q)).trans ((add_assoc _ _ _).ge.trans hB))
        (norm_nonneg _)
    simpa only [U, ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, pathPotential, ContinuousMap.coe_mk, fieldPath_add, zero_smul, add_zero]
      using potential_shift_bounds R hR b u (fieldPath x p q) (fieldPath v w q) q t M hN
  change |A (U t) - A (U 0)| ≤ _ ∧ |A (U t) + A (U (-t)) - 2 * A (U 0)| ≤ _
  rw [← map_sub, ← map_add, ← smul_eq_mul (2 : ℝ) (A (U 0)), ← map_smul, ← map_sub]
  exact ⟨edgeAction_le Q hQ _ _ _ _ (by positivity) (fun q => (hU q).1),
    (edgeAction_le Q hQ _ _ _ _ (by positivity) (fun q => (hU q).2)).trans_eq (by ring)⟩

private def pathNoiseSize {m d : ℕ} (T : FiniteTerminalGenealogy d) : PathNoise m T → ℝ :=
  match T with
  | .leaf => fun _ => 0
  | .fork T U => fun w => pathNoiseSize T w.1 + pathNoiseSize U w.2
  | .advance T => fun w => ‖w.1‖ + pathNoiseSize T w.2

private theorem pathNoiseSize_nonneg {m d : ℕ} (T : FiniteTerminalGenealogy d) (w : PathNoise m T) :
    0 ≤ pathNoiseSize T w := by
  induction T with
  | leaf => rfl
  | fork T U ihT ihU => exact add_nonneg (ihT w.1) (ihU w.2)
  | advance T ih => exact add_nonneg (norm_nonneg _) (ih w.2)

private def logWeightCount {d : ℕ} (T : FiniteTerminalGenealogy d) : ℝ :=
  match T with
  | .leaf => 2
  | .fork T U => logWeightCount T + logWeightCount U
  | .advance T => 6 + logWeightCount T

private theorem logWeightCount_nonneg {d : ℕ} (T : FiniteTerminalGenealogy d) :
    0 ≤ logWeightCount T := by
  induction T with
  | leaf => norm_num [logWeightCount]
  | fork T U ihT ihU => exact add_nonneg ihT ihU
  | advance T ih => exact add_nonneg (by norm_num) ih

private def shiftTreeRecord {m : ℕ} (t : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (z : PathRecord m T) (w : PathNoise m T) : PathRecord m T :=
  combineRecord (fun _ p => p.1 + t • p.2) T (z,w)

private theorem pathTreeLog_shift_bounds {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d)
    (b u : Couplings m) (x v : Fin m → ℝ) (z : PathRecord m T) (w : PathNoise m T)
    (t B : ℝ) (hB : ‖u‖ + ‖v‖ + pathNoiseSize T w ≤ B) :
    let L (s : ℝ) := pathTreeLog R (b+s • u) q T (x+s • v) (shiftTreeRecord s T z w)
    let M := |t| * (‖stateEnergy R‖ * B)
    |L t - L 0| ≤ logWeightCount T * M ∧
      |L t + L (-t) - 2 * L 0| ≤ logWeightCount T * M ^ 2 := by
  let M := |t| * (‖stateEnergy R‖ * B)
  have hB₀ : 0 ≤ B := (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (pathNoiseSize_nonneg T w)).trans hB
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  induction T generalizing x v with
  | leaf =>
    let U (s : ℝ) := rowPotential (unitBond R) (b+s • u) 1 (x+s • v)
    let E (s : ℝ) := rowEnergy (unitBond R) (b+s • u) (x+s • v) z
    change |(E t - U t) - (E 0 - U 0)| ≤ 2*M ∧
      |(E t - U t) + (E (-t) - U (-t)) - 2*(E 0 - U 0)| ≤ 2*M^2
    have hN : ‖stateEnergy R (u,v)‖ ≤ ‖stateEnergy R‖ * B := by
      apply (potential_energy_norm_le R _ _).trans
      exact mul_le_mul_of_nonneg_left (by simpa only [pathNoiseSize, add_zero] using hB) (norm_nonneg _)
    obtain ⟨hp₁,hp₂⟩ := potential_shift_bounds R hR b u x v 1 t _ hN
    have he₁ : |E t - E 0| ≤ M := by
      simpa only [E, zero_smul, add_zero] using (energy_shift_norm_le R b u x v z t).trans
        (mul_le_mul_of_nonneg_left hN (abs_nonneg _))
    have he₂ : E t + E (-t) - 2 * E 0 = 0 := by
      simpa only [E, zero_smul, add_zero] using energy_shift_center R b u x v z t
    have hU₁ : |U t - U 0| ≤ M := by simpa only [U, zero_smul, add_zero] using hp₁
    have hU₂ : |U t + U (-t) - 2*U 0| ≤ 2*M^2 := by simpa only [U, zero_smul, add_zero] using hp₂
    constructor
    · rw [show (E t - U t) - (E 0 - U 0) = (E t - E 0) - (U t - U 0) by ring]
      exact (abs_sub _ _).trans ((add_le_add he₁ hU₁).trans_eq (by ring))
    · rw [show (E t - U t) + (E (-t) - U (-t)) - 2*(E 0 - U 0) =
          (E t + E (-t) - 2*E 0) - (U t + U (-t) - 2*U 0) by ring,
        he₂, zero_sub, abs_neg]
      exact hU₂
  | @advance d T ih =>
    let a := q (d+1)
    let c := q d
    let X := fieldPath x z.1
    let V := fieldPath v w.1
    let E (s : ℝ) := retainedPathLogDensity (unitBond R) (b+s • u) a c
      (fieldPath (x+s • v) (z.1+s • w.1))
    let F (s : ℝ) := pathTreeLog R (b+s • u) q T (X c+s • V c)
      (shiftTreeRecord s T z.2 w.2)
    have hF : ‖u‖ + ‖V c‖ + pathNoiseSize T w.2 ≤ B := by
      calc
        _ ≤ ‖u‖ + (‖v‖ + ‖w.1‖) + pathNoiseSize T w.2 :=
          add_le_add (add_le_add le_rfl (fieldPath_le _ _ _)) le_rfl
        _ = ‖u‖ + ‖v‖ + pathNoiseSize T.advance w := by rw [pathNoiseSize]; ring
        _ ≤ _ := hB
    have hE : ‖u‖ + ‖v‖ + ‖w.1‖ ≤ B := by
      change ‖u‖ + ‖v‖ + (‖w.1‖ + pathNoiseSize T w.2) ≤ B at hB
      linarith [pathNoiseSize_nonneg T w.2]
    obtain ⟨he₁,he₂⟩ : |E t - E 0| ≤ 3*M ∧
        |E t + E (-t) - 2*E 0| ≤ 6*M^2 := edge_shift_bounds R hR b u x v _ _ _ _ t B hE
    obtain ⟨hf₁,hf₂⟩ : |F t - F 0| ≤ logWeightCount T * M ∧
        |F t + F (-t) - 2*F 0| ≤ logWeightCount T * M^2 := by
      exact ih (X c) (V c) z.2 w.2 hF
    have hlog (s : ℝ) :
        pathTreeLog R (b+s • u) q T.advance (x+s • v)
          (shiftTreeRecord s T.advance z w) = E s + F s := by
      change E s + pathTreeLog R (b+s • u) q T
        (fieldPath (x+s • v) (z.1+s • w.1) c) (shiftTreeRecord s T z.2 w.2) = _
      rw [fieldPath_add]
      rfl
    simp only [hlog, logWeightCount]
    constructor
    · rw [show E t + F t - (E 0 + F 0) = (E t - E 0) + (F t - F 0) by ring]
      exact (abs_add_le _ _).trans ((add_le_add he₁ hf₁).trans (by nlinarith))
    · rw [show E t + F t + (E (-t) + F (-t)) - 2*(E 0 + F 0) =
          (E t + E (-t) - 2*E 0) + (F t + F (-t) - 2*F 0) by ring]
      exact (abs_add_le _ _).trans ((add_le_add he₂ hf₂).trans_eq (by ring))
  | fork T U ihT ihU =>
    let F (s : ℝ) := pathTreeLog R (b+s • u) q T (x+s • v) (shiftTreeRecord s T z.1 w.1)
    let G (s : ℝ) := pathTreeLog R (b+s • u) q U (x+s • v) (shiftTreeRecord s U z.2 w.2)
    have hT : ‖u‖ + ‖v‖ + pathNoiseSize T w.1 ≤ B := by
      change ‖u‖ + ‖v‖ + (pathNoiseSize T w.1 + pathNoiseSize U w.2) ≤ B at hB
      linarith [pathNoiseSize_nonneg U w.2]
    have hU : ‖u‖ + ‖v‖ + pathNoiseSize U w.2 ≤ B := by
      change ‖u‖ + ‖v‖ + (pathNoiseSize T w.1 + pathNoiseSize U w.2) ≤ B at hB
      linarith [pathNoiseSize_nonneg T w.1]
    obtain ⟨hf₁,hf₂⟩ : |F t - F 0| ≤ logWeightCount T * M ∧
        |F t + F (-t) - 2*F 0| ≤ logWeightCount T * M^2 := by
      exact ihT x v z.1 w.1 hT
    obtain ⟨hg₁,hg₂⟩ : |G t - G 0| ≤ logWeightCount U * M ∧
        |G t + G (-t) - 2*G 0| ≤ logWeightCount U * M^2 := by
      exact ihU x v z.2 w.2 hU
    change |F t + G t - (F 0 + G 0)| ≤ (logWeightCount T + logWeightCount U)*M ∧
      |F t + G t + (F (-t) + G (-t)) - 2*(F 0 + G 0)| ≤ (logWeightCount T + logWeightCount U)*M^2
    constructor
    · rw [show F t + G t - (F 0 + G 0) = (F t - F 0) + (G t - G 0) by ring]
      exact (abs_add_le _ _).trans ((add_le_add hf₁ hg₁).trans_eq (by ring))
    · rw [show F t + G t + (F (-t) + G (-t)) - 2*(F 0 + G 0) =
          (F t + F (-t) - 2*F 0) + (G t + G (-t) - 2*G 0) by ring]
      exact (abs_add_le _ _).trans ((add_le_add hf₂ hg₂).trans_eq (by ring))

private theorem shiftTreeRecord_zero {m d : ℕ} (T : FiniteTerminalGenealogy d)
    (z : PathRecord m T) (w : PathNoise m T) : shiftTreeRecord 0 T z w = z := by
  induction T with
  | leaf => rfl
  | advance T ih =>
    change (z.1 + (0 : ℝ) • w.1, shiftTreeRecord 0 T z.2 w.2) = z
    simp only [zero_smul, add_zero, ih, Prod.eta]
  | fork T U ihT ihU =>
    exact Prod.ext (ihT z.1 w.1) (ihU z.2 w.2)

private def fullNoiseSize {m d : ℕ} (T : FiniteTerminalGenealogy d)
    (w : Couplings m × PathNoise m T) : ℝ := ‖w.1‖ + pathNoiseSize T w.2

private theorem fullNoiseSize_nonneg {m d : ℕ} (T : FiniteTerminalGenealogy d)
    (w : Couplings m × PathNoise m T) : 0 ≤ fullNoiseSize T w :=
  add_nonneg (norm_nonneg _) (pathNoiseSize_nonneg T w.2)

private theorem pathLogWeight_shift_bounds {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d)
    (z : Couplings m × PathRecord m T) (w : Couplings m × PathNoise m T) (t : ℝ) :
    let L (s : ℝ) := pathLogWeight R q T (addPathRecord T s (z,w))
    let M := |t| * (‖stateEnergy R‖ * fullNoiseSize T w)
    |L t - pathLogWeight R q T z| ≤ (2+logWeightCount T) * M ∧
      |L t + L (-t) - 2 * pathLogWeight R q T z| ≤ (2+logWeightCount T) * M ^ 2 := by
  let B := fullNoiseSize T w
  let M := |t| * (‖stateEnergy R‖ * B)
  have hM : 0 ≤ M := by dsimp only [M]; positivity [fullNoiseSize_nonneg T w]
  let E (s : ℝ) := rowPotential (unitBond R) (z.1+s • w.1) 0 0
  let F (s : ℝ) := pathTreeLog R (z.1+s • w.1) q T 0 (shiftTreeRecord s T z.2 w.2)
  have hN : ‖stateEnergy R (w.1,0)‖ ≤ ‖stateEnergy R‖ * B := by
    apply (potential_energy_norm_le R _ _).trans
    rw [norm_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pathNoiseSize_nonneg T w.2)) (norm_nonneg _)
  obtain ⟨he₁,he₂⟩ : |E t - E 0| ≤ M ∧ |E t + E (-t) - 2*E 0| ≤ 2*M^2 := by
    simpa only [E, smul_zero, add_zero, zero_smul] using potential_shift_bounds R hR z.1 w.1 0 0 0 t _ hN
  obtain ⟨hf₁,hf₂⟩ : |F t - F 0| ≤ logWeightCount T * M ∧
      |F t + F (-t) - 2*F 0| ≤ logWeightCount T * M^2 := by
    simpa only [F, norm_zero, smul_zero, add_zero] using
      pathTreeLog_shift_bounds R hR q T z.1 w.1 0 0 z.2 w.2 t B (by simp [B, fullNoiseSize])
  have h₀ : pathLogWeight R q T z = R.s * E 0 + F 0 := by
    simp only [pathLogWeight, E, F, zero_smul, add_zero, shiftTreeRecord_zero]
  change |R.s * E t + F t - pathLogWeight R q T z| ≤ _ ∧
    |R.s * E t + F t + (R.s * E (-t) + F (-t)) - 2 * pathLogWeight R q T z| ≤ _
  rw [h₀]
  have hs : 0 ≤ R.s := hR.1.1.le
  constructor
  · rw [show R.s * E t + F t - (R.s * E 0 + F 0) =
        R.s * (E t - E 0) + (F t - F 0) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg hs]
    exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hR.1.2.le).trans he₁) hf₁).trans (by nlinarith)
  · rw [show R.s*E t + F t + (R.s*E (-t) + F (-t)) - 2*(R.s*E 0 + F 0) =
        R.s*(E t + E (-t) - 2*E 0) + (F t + F (-t) - 2*F 0) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg hs]
    exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hR.1.2.le).trans he₂) hf₂).trans_eq (by ring)

private def clockChangeBound {m : ℕ} (W : CascadeRow m) : ℝ :=
  ((m : ℝ) * ‖rowGaussianEnergy m‖ ^ 2) * rowClockIncrement W 0 1

private theorem clockChangeBound_nonneg {m : ℕ} (W : CascadeRow m) (hW : AdmissibleRow W) :
    0 ≤ clockChangeBound W :=
  mul_nonneg (by positivity) (rowClockIncrement_nonneg W (fun i => (hW.2.2.2 i).2.1) (by norm_num))

private theorem pathLogWeight_clock_abs_sub_le {m d : ℕ} (R S W : CascadeRow m)
    (hR : AdmissibleRow R) (hS : AdmissibleRow S) (hW : AdmissibleRow W)
    (t : ℝ) (hc : ∀ i a, S.clock i a = R.clock i a + t^2 * W.clock i a)
    (hμ : S.μ = R.μ) (hs : S.s = R.s)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (z : Couplings m × PathRecord m T) :
    |pathLogWeight S q T z - pathLogWeight R q T z| ≤
      (2+logWeightCount T) * clockChangeBound W * t^2 := by
  let R₀ := unitBond R
  let S₀ := unitBond S
  let W₀ := { W with clock := fun i a => t^2 * W.clock i a }
  let C := clockChangeBound W * t^2
  have hR₀ : AdmissibleRow R₀ := admissible_unitBond R hR
  have hS₀ : AdmissibleRow S₀ := admissible_unitBond S hS
  have hW₀ (i : Fin m) : Monotone (W₀.clock i) :=
    fun _ _ hab => mul_le_mul_of_nonneg_left ((hW.2.2.2 i).2.1 hab) (sq_nonneg _)
  have hC : 0 ≤ C := mul_nonneg (clockChangeBound_nonneg W hW) (sq_nonneg _)
  have hsum : ((m : ℝ) * ‖rowGaussianEnergy m‖ ^ 2) * rowClockIncrement W₀ 0 1 = C := by
    simp only [rowClockIncrement, W₀, ← mul_sub, ← Finset.mul_sum, C, clockChangeBound]
    ring
  have hpot (a : Level) (x : Fin m → ℝ) :
      |rowPotential S₀ z.1 a x - rowPotential R₀ z.1 a x| ≤ C := by
    rw [← hsum]
    apply (potential_clock_abs_sub_le R₀ S₀ W₀ hR₀ hS₀ hW₀ hc hμ _ rfl a x).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← rowClockIncrement_add W₀ 0 a 1]
    exact le_add_of_nonneg_left (rowClockIncrement_nonneg W₀ hW₀ a.property.1)
  have hedge (a b : Level) (X : RetainedRowPath m) :
      |retainedPathLogDensity S₀ z.1 a b X - retainedPathLogDensity R₀ z.1 a b X| ≤ 3*C := by
    have haction (F : C(Level, ℝ)) : edgeAction S₀ a b F = edgeAction R₀ a b F := by
      simp only [edgeAction, LinearMap.coe_mk, AddHom.coe_mk,
        show S₀.μ = R₀.μ from hμ, show S₀.s = R₀.s from hs]
    change |edgeAction S₀ a b (pathPotential S₀ hS₀ z.1 X) -
      edgeAction R₀ a b (pathPotential R₀ hR₀ z.1 X)| ≤ _
    rw [haction, ← map_sub]
    exact edgeAction_le R₀ hR₀ a b _ C hC (fun r => hpot r (X r))
  have htree {i : ℕ} (T₀ : FiniteTerminalGenealogy i) (x : Fin m → ℝ) (v : PathRecord m T₀) :
      |pathTreeLog S z.1 q T₀ x v - pathTreeLog R z.1 q T₀ x v| ≤ logWeightCount T₀ * C := by
    induction T₀ generalizing x with
    | leaf =>
      change |(rowEnergy S₀ z.1 x v - rowPotential S₀ z.1 1 x) -
        (rowEnergy R₀ z.1 x v - rowPotential R₀ z.1 1 x)| ≤ 2*C
      have he : rowEnergy S₀ z.1 x v = rowEnergy R₀ z.1 x v := rfl
      rw [he, sub_sub_sub_cancel_left, abs_sub_comm]
      exact (hpot 1 x).trans (by linarith)
    | @advance i T₀ ih =>
      let X := fieldPath x v.1
      let eS := retainedPathLogDensity S₀ z.1 (q (i+1)) (q i) X
      let eR := retainedPathLogDensity R₀ z.1 (q (i+1)) (q i) X
      let fS := pathTreeLog S z.1 q T₀ (X (q i)) v.2
      let fR := pathTreeLog R z.1 q T₀ (X (q i)) v.2
      change |eS + fS - (eR + fR)| ≤ (6 + logWeightCount T₀) * C
      rw [show eS + fS - (eR + fR) = (eS-eR)+(fS-fR) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hedge _ _ X) (ih (X (q i)) v.2)).trans (by nlinarith))
    | fork T₀ U ihT ihU =>
      let fS := pathTreeLog S z.1 q T₀ x v.1
      let fR := pathTreeLog R z.1 q T₀ x v.1
      let gS := pathTreeLog S z.1 q U x v.2
      let gR := pathTreeLog R z.1 q U x v.2
      change |fS + gS - (fR + gR)| ≤ (logWeightCount T₀ + logWeightCount U)*C
      rw [show fS + gS - (fR + gR) = (fS-fR)+(gS-gR) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (ihT x v.1) (ihU x v.2)).trans_eq (by ring))
  let eS := rowPotential S₀ z.1 0 0
  let eR := rowPotential R₀ z.1 0 0
  let fS := pathTreeLog S z.1 q T 0 z.2
  let fR := pathTreeLog R z.1 q T 0 z.2
  change |S.s*eS+fS-(R.s*eR+fR)| ≤ _
  rw [hs, show R.s*eS+fS-(R.s*eR+fR) = R.s*(eS-eR)+(fS-fR) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hR.1.1.le]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hR.1.2.le).trans (hpot 0 0))
    (htree T 0 z.2)).trans (by dsimp only [C] at *; nlinarith)

private theorem abs_exp_sub_one_le_exp {x A : ℝ} (hx : |x| ≤ A) :
    |Real.exp x - 1| ≤ Real.exp A * |x| := by
  have h := (convex_Iic A).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => Real.differentiableAt_exp (x := t))
    (fun t (ht : t ∈ Iic A) => by
      rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ht)
    (show (0:ℝ) ∈ Iic A from (abs_nonneg x).trans hx)
    (show x ∈ Iic A from (le_abs_self x).trans hx)
  simpa only [Real.norm_eq_abs, Real.exp_zero, sub_zero] using h

private theorem abs_exp_sub_one_sub_linear_le (x : ℝ) :
    |Real.exp x - 1 - x| ≤ Real.exp |x| * |x| ^ 2 := by
  let f (u : ℝ) := Real.exp u - 1 - u
  have hf (u : ℝ) : HasDerivAt f (Real.exp u - 1) u :=
    ((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u)
  have h := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (hf u).differentiableAt)
    (fun u (hu : u ∈ Icc (-|x|) |x|) => by
      rw [(hf u).deriv, Real.norm_eq_abs]
      exact (abs_exp_sub_one_le_exp (abs_le.mpr hu)).trans
        (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (Real.exp_pos _).le))
    (show (0:ℝ) ∈ Icc (-|x|) |x| from ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩)
    (show x ∈ Icc (-|x|) |x| from abs_le.mp le_rfl)
  simpa only [f, Real.norm_eq_abs, Real.exp_zero, sub_self, sub_zero, pow_two, mul_assoc] using h

private theorem exponential_pair_estimate (a b c t D E r : ℝ)
    (ht : |t| ≤ 1) (hD : 0 ≤ D) (hE : 0 ≤ E) (hr : 0 ≤ r)
    (ha : |a-c| ≤ |t| * (D*r)) (hb : |b-c| ≤ |t| * (D*r))
    (hc : |a+b-2*c| ≤ t^2 * (E*r^2)) :
    |Real.exp a + Real.exp b - 2 * Real.exp c| ≤
      (4 * (2 * D^2 + E) * t^2) * (Real.exp c * Real.exp ((D+1)*r)) := by
  let x := a-c
  let y := b-c
  have hDr : 0 ≤ D*r := mul_nonneg hD hr
  have h₁ (v : ℝ) (hv : |v| ≤ |t| * (D*r)) :
      |Real.exp v - 1 - v| ≤ Real.exp (D*r) * (|t| *(D*r))^2 := by
    apply (abs_exp_sub_one_sub_linear_le v).trans
    exact mul_le_mul (Real.exp_le_exp.mpr (hv.trans (mul_le_of_le_one_left hDr ht)))
      (pow_le_pow_left₀ (abs_nonneg _) hv 2) (by positivity) (by positivity)
  have he : 1 ≤ Real.exp (D*r) := Real.one_le_exp hDr
  have hr₂ : r^2 ≤ 4 * Real.exp r := by
    have hh : r/2 ≤ Real.exp (r/2) := (le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1)).trans (Real.add_one_le_exp _)
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ r/2) hh 2
    rw [pow_two (Real.exp (r/2)), ← Real.exp_add, show r/2+r/2=r by ring] at h
    nlinarith
  have hx : a = c + x := by dsimp [x]; ring
  have hy : b = c + y := by dsimp [y]; ring
  have heq : Real.exp a + Real.exp b - 2*Real.exp c =
      Real.exp c * (((Real.exp x - 1 - x)+(Real.exp y - 1 - y))+(x+y)) := by
    conv_lhs => rw [hx, hy, Real.exp_add, Real.exp_add]
    ring
  rw [heq, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have hxy : |x+y| ≤ t^2 * (E*r^2) := by
    have hxy : x+y = a+b-2*c := by dsimp [x,y]; ring
    rwa [hxy]
  calc
    _ ≤ Real.exp c * ((Real.exp (D*r) * (|t| *(D*r))^2 +
        Real.exp (D*r) * (|t| *(D*r))^2) + t^2 * (E*r^2)) :=
      mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h₁ x ha) (h₁ y hb))) hxy))
        (Real.exp_pos _).le
    _ ≤ Real.exp c * ((Real.exp (D*r) * (|t| *(D*r))^2 +
        Real.exp (D*r) * (|t| *(D*r))^2) + Real.exp (D*r) * (t^2 * (E*r^2))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (mul_nonneg hE (sq_nonneg _))) he))
        (Real.exp_pos _).le
    _ = (4 * (2 * D^2 + E) * t^2) * (Real.exp c * (r^2/4 * Real.exp (D*r))) := by
      rw [mul_pow, sq_abs]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [add_mul, one_mul, Real.exp_add, mul_comm (r^2/4)]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

private theorem integrable_exp_edgeNoise {m : ℕ} (W : CascadeRow m) (hW : AdmissibleRow W)
    (a b : Level) (A : ℝ) (hA : 0 ≤ A) :
    Integrable (fun z : PathFields m => Real.exp (A * ‖z‖)) (edgeNoiseLaw W hW a b) := by
  rw [edgeNoiseLaw, integrable_map_measure ((measurable_norm.const_mul A).exp.aestronglyMeasurable)
    (measurable_edgeNoise W hW a b).aemeasurable]
  apply (SKUpper.integrable_exp_rowNoiseSize W A).mono'
    (((measurable_edgeNoise W hW a b).norm.const_mul A).exp.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro w
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hA
  rw [pi_norm_le_iff_of_nonneg (SKUpper.rowNoiseSize_nonneg W w)]
  intro i
  apply (ContinuousMap.norm_le _ (SKUpper.rowNoiseSize_nonneg W w)).mpr
  intro q
  let r := max a (min b q)
  have h := SKUpper.norm_edgeField_le W hW a r 0 w
  have hx : edgeField W a 0 w r i = edgeNoise W hW a b w i q := by
    change (0:ℝ) + Paper.canonicalBrownian _ _ = Paper.canonicalBrownian _ _
    rw [zero_add]
    rfl
  rw [← hx]
  exact (norm_le_pi_norm _ _).trans (by simpa only [norm_zero, zero_add] using h)

private theorem integrable_exp_bondNoise {m : ℕ} (W : CascadeRow m)
    (hz : W.bondShift = 0) (A : ℝ) (hA : 0 ≤ A) :
    Integrable (fun z : Couplings m => Real.exp (A * ‖z‖)) (bondNoiseLaw W) := by
  let C := ∑ e : Edge m, Real.sqrt (W.bondVar e)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun e _ => Real.sqrt_nonneg (W.bondVar e))
  rw [bondNoiseLaw, integrable_map_measure ((measurable_norm.const_mul A).exp.aestronglyMeasurable)
    (measurable_bondSample W).aemeasurable]
  apply (SKUpper.integrable_exp_couplingNorm m (mul_nonneg hA hC)).mono'
    (((measurable_bondSample W).norm.const_mul A).exp.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro g
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hA
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))]
  intro e
  simp only [bondSample, hz, Pi.zero_apply, add_zero, norm_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (Finset.single_le_sum (fun i _ => Real.sqrt_nonneg (W.bondVar i)) (Finset.mem_univ e))
    (norm_le_pi_norm _ _) (norm_nonneg _) hC

private theorem integrable_exp_pathNoise {m d : ℕ} (W : CascadeRow m) (hW : AdmissibleRow W)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (A : ℝ) (hA : 0 ≤ A) :
    Integrable (fun w => Real.exp (A * pathNoiseSize T w))
      (productRecordMeasure (fun j => edgeNoiseLaw W hW (q (j+1)) (q j)) (Measure.dirac ()) T) := by
  induction T with
  | leaf =>
    change Integrable (fun _ : Unit => Real.exp (A*0)) (Measure.dirac ())
    simpa only [mul_zero, Real.exp_zero] using
      (integrable_const (μ := Measure.dirac ()) (1:ℝ))
  | @advance d T ih =>
    simpa only [pathNoiseSize, mul_add, Real.exp_add, productRecordMeasure] using
      (integrable_exp_edgeNoise W hW (q (d+1)) (q d) A hA).mul_prod ih
  | fork T U ihT ihU =>
    simpa only [pathNoiseSize, mul_add, Real.exp_add, productRecordMeasure] using ihT.mul_prod ihU

private theorem integrable_exp_fullNoise {m d : ℕ} (W : CascadeRow m) (hW : AdmissibleRow W)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (hz : W.bondShift = 0) (A : ℝ) (hA : 0 ≤ A) :
    Integrable (fun w => Real.exp (A * (1 + fullNoiseSize T w))) (perturbationReference W hW q T) := by
  simpa only [fullNoiseSize, perturbationReference, mul_add, mul_one, Real.exp_add] using
    ((integrable_exp_bondNoise W hz A hA).mul_prod
      (integrable_exp_pathNoise W hW q T A hA)).const_mul (Real.exp A)

private def pathMoment {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (F : PathRecord m T → ℝ) : ℝ :=
  ∫ z, Real.exp (pathLogWeight R q T z) * F z.2 ∂pathReference R hR q T

private theorem stateEnergy_eq {m : ℕ} (R S : CascadeRow m) : stateEnergy R = stateEnergy S := rfl

set_option maxHeartbeats 800000 in

private theorem pathMoment_clock_bond_comparison {m d : ℕ} (W : CascadeRow m) (hW : AdmissibleRow W)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (hq : Antitone q)
    (h₁ : q 0 = 1) (h₀ : q d = 0) (hz : W.bondShift = 0)
    (F : PathRecord m T → ℝ) (hF : Measurable F) (B : ℝ) (hB : 0 ≤ B)
    (hFb : ∀ z, |F z| ≤ B)
    (hspin : ∀ t (z : Couplings m × PathRecord m T) w, F (addPathRecord T t (z,w)).2 = F z.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R S : CascadeRow m) (hR : AdmissibleRow R) (hS : AdmissibleRow S)
      (t : ℝ), |t| ≤ 1 →
      (∀ i a, S.clock i a = R.clock i a + t^2 * W.clock i a) →
      (∀ e, S.bondVar e = R.bondVar e + t^2 * W.bondVar e) →
      S.bondShift = R.bondShift → S.μ = R.μ → S.s = R.s →
      |pathMoment S hS q T F - pathMoment R hR q T F| ≤ C * t^2 * rootNormalizer R := by
  let n := 2 + logWeightCount T
  let J := ‖stateEnergy W‖
  let K := clockChangeBound W
  let D := n * (J+K)
  let E := n * (J^2+2*K)
  let A := 4 * (2*D^2+E)
  let f (w : Couplings m × PathNoise m T) := Real.exp ((D+1)*(1+fullNoiseSize T w))
  have hn : 0 ≤ n := add_nonneg (by norm_num) (logWeightCount_nonneg T)
  have hJ : 0 ≤ J := norm_nonneg _
  have hK : 0 ≤ K := clockChangeBound_nonneg W hW
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let ν := perturbationReference W hW q T
  have hf : Integrable f ν := integrable_exp_fullNoise W hW q T hz _ (by positivity)
  let I := ∫ w, f w ∂ν
  have hI : 0 ≤ I := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨A * B * I, by positivity, ?_⟩
  intro R S hR hS t ht hc hv hs hμ hfloor
  let μ := pathReference R hR q T
  let μ' := pathReference S hS q T
  let _ : IsFiniteMeasure μ := pathReference_finite R hR q T
  let p (r : ℝ) := addPathRecord (m := m) T r
  let U (Q : CascadeRow m) (z : Couplings m × PathRecord m T) := Real.exp (pathLogWeight Q q T z)
  let V (Q : CascadeRow m) (z : Couplings m × PathRecord m T) := U Q z * F z.2
  let U₀ := U R
  have hU₀ : Integrable U₀ μ := integrable_path_weight R hR q T hq h₁ h₀
  have hV (Q : CascadeRow m) (hQ : AdmissibleRow Q) :
      Integrable (V Q) (pathReference Q hQ q T) := by
    apply ((integrable_path_weight Q hQ q T hq h₁ h₀).const_mul B).mono'
      (((measurable_pathLogWeight Q hQ q T).exp.mul (hF.comp measurable_snd)).aestronglyMeasurable)
    exact .of_forall fun z => by
      change ‖Real.exp (pathLogWeight Q q T z) * F z.2‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (hFb z.2) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hm (r : ℝ) (hr : r^2 = t^2) : (μ.prod ν).map (p r) = μ' :=
    addPathRecord_map R S W hR hS hW r q T (by simpa only [hr] using hc)
      (by simpa only [hr] using hv) hs hz
  have hmeas (r : ℝ) : Measurable (p r) := measurable_addPathRecord T r
  have hVS : Measurable (V S) := (measurable_pathLogWeight S hS q T).exp.mul (hF.comp measurable_snd)
  have hV₀ : Integrable (fun w => V R w.1) (μ.prod ν) := (hV R hR).comp_fst ν
  have hInt (r : ℝ) (hr : r^2 = t^2) :
      Integrable (fun w => V S (p r w)) (μ.prod ν) := by
    have h := hV S hS
    change Integrable (V S) μ' at h
    rwa [← hm r hr, integrable_map_measure hVS.aestronglyMeasurable (hmeas r).aemeasurable] at h
  have hEq (r : ℝ) (hr : r^2 = t^2) :
      (∫ w, V S (p r w) ∂μ.prod ν) = pathMoment S hS q T F := by
    rw [← integral_map (hmeas r).aemeasurable hVS.aestronglyMeasurable, hm r hr]
    rfl
  let G (w : (Couplings m × PathRecord m T) × (Couplings m × PathNoise m T)) :=
    V S (p t w) + V S (p (-t) w) - 2 * V R w.1
  have hGval : (∫ w, G w ∂μ.prod ν) =
      2 * (pathMoment S hS q T F - pathMoment R hR q T F) := by
    have hsub : (∫ w, G w ∂μ.prod ν) =
        (∫ w, V S (p t w) + V S (p (-t) w) ∂μ.prod ν) -
          ∫ w, 2 * V R w.1 ∂μ.prod ν := by
      simpa only [G, Pi.add_apply, Pi.sub_apply] using
        integral_sub ((hInt t rfl).add (hInt (-t) (by ring))) (hV₀.const_mul 2)
    have hadd : (∫ w, V S (p t w) + V S (p (-t) w) ∂μ.prod ν) =
        pathMoment S hS q T F + pathMoment S hS q T F := by
      calc
        _ = (∫ w, V S (p t w) ∂μ.prod ν) + ∫ w, V S (p (-t) w) ∂μ.prod ν := by
          simpa only [Pi.add_apply] using integral_add (hInt t rfl) (hInt (-t) (by ring))
        _ = _ := congrArg₂ (· + ·) (hEq t rfl) (hEq (-t) (by ring))
    rw [hsub, hadd, integral_const_mul, integral_fun_fst, probReal_univ, one_smul]
    change _ = 2 * (_ - ∫ w, V R w ∂μ)
    ring
  have hPt (w : (Couplings m × PathRecord m T) × (Couplings m × PathNoise m T)) :
      ‖G w‖ ≤ (A * B * t^2) * (U₀ w.1 * f w.2) := by
    let r := 1+fullNoiseSize T w.2
    let l₀ := pathLogWeight R q T w.1
    let l (u : ℝ) := pathLogWeight R q T (p u w)
    let L (u : ℝ) := pathLogWeight S q T (p u w)
    have hr₀ := fullNoiseSize_nonneg T w.2
    have hr : 1 ≤ r := by dsimp [r]; linarith
    have hc' (u : ℝ) : |L u - l u| ≤ n * K * t^2 :=
      pathLogWeight_clock_abs_sub_le R S W hR hS hW t hc hμ hfloor q T (p u w)
    have hl (u : ℝ) : |l u - l₀| ≤ n * (|u| *(J*fullNoiseSize T w.2)) := by
      simpa only [stateEnergy_eq R W] using
        (pathLogWeight_shift_bounds R hR q T w.1 w.2 u).1
    have hl₂ : |l t + l (-t) - 2*l₀| ≤ n * (|t| *(J*fullNoiseSize T w.2))^2 := by
      simpa only [stateEnergy_eq R W] using
        (pathLogWeight_shift_bounds R hR q T w.1 w.2 t).2
    have ht₂ : t^2 ≤ |t| := by
      calc
        t^2 = |t| * |t| := by rw [← pow_two, sq_abs]
        _ ≤ |t| := (mul_le_mul_of_nonneg_left ht (abs_nonneg t)).trans_eq (mul_one _)
    have h₁' (u : ℝ) (hu : |u| = |t|) : |L u - l₀| ≤ |t| * (D*r) := by
      rw [show L u - l₀ = (L u - l u)+(l u - l₀) by ring]
      apply ((abs_add_le _ _).trans (add_le_add (hc' u) (hl u))).trans
      rw [hu]
      have hK' := mul_le_mul_of_nonneg_left ht₂ (mul_nonneg hn hK)
      have hr' := mul_le_mul_of_nonneg_left (show fullNoiseSize T w.2 ≤ r by dsimp [r]; linarith) hJ
      have hJ' := mul_le_mul_of_nonneg_left hr' (mul_nonneg hn (abs_nonneg t))
      have hK'' := mul_le_mul_of_nonneg_left hr (mul_nonneg (mul_nonneg hn hK) (abs_nonneg t))
      dsimp only [D]
      nlinarith
    have h₂' : |L t + L (-t) - 2*l₀| ≤ t^2 * (E*r^2) := by
      rw [show L t + L (-t) - 2*l₀ =
        ((L t-l t)+(L (-t)-l (-t))) + (l t+l (-t)-2*l₀) by ring]
      apply ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hc' t) (hc' (-t)))) hl₂)).trans
      have hNr : (fullNoiseSize T w.2)^2 ≤ r^2 :=
        pow_le_pow_left₀ hr₀ (by dsimp [r]; linarith) 2
      have hRr : (1:ℝ)^2 ≤ r^2 := pow_le_pow_left₀ zero_le_one hr 2
      have hJr := mul_le_mul_of_nonneg_left hNr (show 0 ≤ n*t^2*J^2 by positivity)
      have hKr := mul_le_mul_of_nonneg_left hRr (show 0 ≤ n*t^2*K by positivity)
      rw [mul_pow, sq_abs]
      dsimp only [E]
      nlinarith
    have hExp := exponential_pair_estimate (L t) (L (-t)) l₀ t D E r ht hD hE (by linarith)
      (h₁' t rfl) (h₁' (-t) (abs_neg _)) h₂'
    have hG' : G w = (Real.exp (L t)+Real.exp (L (-t))-2*Real.exp l₀) * F w.1.2 := by
      simp only [G, V, U, p, hspin, L, l₀]
      ring
    rw [hG', Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hExp (hFb _) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hA (sq_nonneg _)) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))).trans_eq (by
      change _ = (A * B * t^2) * (Real.exp l₀ * Real.exp ((D+1)*r))
      dsimp only [A]
      ring)
  have hi := norm_integral_le_of_norm_le (hU₀.mul_prod hf |>.const_mul (A * B * t^2))
    (Filter.Eventually.of_forall hPt)
  rw [hGval, integral_const_mul, integral_prod_mul, integral_path_weight R hR q T hq h₁ h₀,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hi
  change 2 * |pathMoment S hS q T F - pathMoment R hR q T F| ≤
    (A * B * t^2) * (rootNormalizer R * I) at hi
  nlinarith [abs_nonneg (pathMoment S hS q T F - pathMoment R hR q T F)]

section ClockRegularity

open Paper QuantitativeFollowup
open scoped ENNReal Classical

private theorem floorBounds (D : Trial) : D.s ∈ Ico (0 : ℝ) 1 :=
  ⟨D.floorRange.1.le, lt_of_le_of_lt D.floorRange.2 (by norm_num)⟩

private theorem oldTime_lt_one (D : Trial) (hρ : 0 < D.ρ) : oldTime D < 1 := by
  dsimp [oldTime]
  linarith

private theorem overlap_monotone (D : Trial) (hβ : D.β ≠ 0) (hρ : 0 < D.ρ) :
    Monotone (expectedSelfOverlap D) :=
  vectorMeanOverlap_monotone D.profile.val D.β (oldTime D) D.s hβ (oldTime_lt_one D hρ)

private theorem overlap_continuous (D : Trial) : Continuous (expectedSelfOverlap D) :=
  continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem integrable_level (f : Level → ℝ) (hf : Continuous f)
    (μ : Measure Level) [IsFiniteMeasure μ] : Integrable f μ := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ

private theorem integrable_sq_sub_unit {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfunit : ∀ a, f a ∈ Icc (0 : ℝ) 1) (hgunit : ∀ a, g a ∈ Icc (0 : ℝ) 1) :
    Integrable (fun a => (f a - g a) ^ 2) μ := by
  refine (integrable_const (1 : ℝ)).mono' ((hf.sub hg).pow_const 2).aestronglyMeasurable ?_
  refine Eventually.of_forall fun a => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h₁ := hfunit a
  have h₂ := hgunit a
  nlinarith [mul_nonneg (show 0 ≤ 1 - (f a - g a) by linarith [h₁.2, h₂.1])
    (show 0 ≤ 1 + (f a - g a) by linarith [h₁.1, h₂.2])]

private theorem rankPrefix_ae (m : ℝ) (A : Set ℝ) (hA : A ⊆ Ioo 0 m)
    (hLower : ∀ {u v}, 0 < u → v ∈ A → u < v → u ∈ A) :
    A =ᵐ[volume] Ioo 0 (volume.real A) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  let t := sSup A
  have hb : BddAbove A := ⟨m, fun _ hx => (hA hx).2.le⟩
  have hupper : A ⊆ Ioc 0 t := fun _ hx => ⟨(hA hx).1, le_csSup hb hx⟩
  have hlower : Ioo 0 t ⊆ A := by
    intro w hw
    obtain ⟨v, hv, hwv⟩ := exists_lt_of_lt_csSup hne hw.2
    exact hLower hw.1 hv hwv
  have heq : A =ᵐ[volume] Ioo 0 t := by
    filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := t)).symm] with w hw
    exact propext ⟨fun ha => hw.mp (hupper ha), fun ha => hlower ha⟩
  have ht : 0 ≤ t := by
    obtain ⟨v, hv⟩ := hne
    exact (hA hv).1.le.trans (hupper hv).2
  have hvol : volume.real A = t := by
    rw [Measure.real, measure_congr heq, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht]
  rwa [hvol]

private def rankPenalty (m : ℝ) (C : ℝ → ℝ) (Q : ℝ → Level) : ℝ :=
  ∫ w in Ioo 0 m, ((Q w : ℝ) - C w) ^ 2

private def centerPrimitive (C : ℝ → ℝ) (x u : ℝ) : ℝ :=
  ∫ w in Ioo 0 u, C w - x

private def rankDistribution (m : ℝ) (Q : ℝ → Level) (x : ℝ) : ℝ :=
  ((volume.restrict (Ioo 0 m)).map Q).real {q : Level | (q : ℝ) < x}

private theorem rankPenalty_formula (m : ℝ) (C : ℝ → ℝ) (Q : ℝ → Level)
    (hC : Measurable C) (hCunit : ∀ w, C w ∈ Icc (0 : ℝ) 1)
    (hQ : Measurable Q) (hQmono : Monotone Q) :
    IntegrableOn (fun x => centerPrimitive C x (rankDistribution m Q x)) (Ioo 0 1) volume ∧
      rankPenalty m C Q = (∫ w in Ioo 0 m, (1 - C w) ^ 2) +
        2 * ∫ x in Ioo (0 : ℝ) 1, centerPrimitive C x (rankDistribution m Q x) := by
  let M : Measure ℝ := volume.restrict (Ioo 0 m)
  let L : Measure ℝ := volume.restrict (Ioo 0 1)
  let f : ℝ × ℝ → ℝ := fun p => if (Q p.1 : ℝ) < p.2 then C p.1 - p.2 else 0
  have hQc := measurable_subtype_coe.comp hQ
  have hmf : Measurable f :=
    Measurable.ite (measurableSet_lt (hQc.comp measurable_fst) measurable_snd)
      ((hC.comp measurable_fst).sub measurable_snd) measurable_const
  have hif : Integrable f (M.prod L) := by
    refine (integrable_const (1 : ℝ)).mono' hmf.aestronglyMeasurable ?_
    change ∀ᵐ p ∂M.prod L, ‖f p‖ ≤ (1 : ℝ)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hmf.norm measurable_const)).2
    refine Eventually.of_forall fun w => ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
      with x hx
    dsimp [f]
    split_ifs
    · rw [abs_le]
      exact ⟨by linarith [(hCunit w).1, hx.2], by linarith [(hCunit w).2, hx.1]⟩
    · simp
  have hrow (w : ℝ) :
      (∫ x, f (w, x) ∂L) = (((Q w : ℝ) - C w) ^ 2 - (1 - C w) ^ 2) / 2 := by
    have hcut : Ioi (Q w : ℝ) ∩ Ioo 0 1 = Ioo (Q w : ℝ) 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (Q w).property.1.trans_lt h.1, h.2⟩⟩
    change (∫ x, (Ioi (Q w : ℝ)).indicator (fun x => C w - x) x ∂L) = _
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    rw [hcut, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (Q w).property.2, integral_const_sub_id]
    ring
  have hcol (x : ℝ) : (∫ w, f (w, x) ∂M) = centerPrimitive C x (rankDistribution m Q x) := by
    let A := {w : ℝ | (Q w : ℝ) < x}
    have hmA : MeasurableSet A := measurableSet_lt hQc measurable_const
    have hae := rankPrefix_ae m (A ∩ Ioo 0 m) inter_subset_right (by
      intro u v hu hv huv
      have hle : (Q u : ℝ) ≤ (Q v : ℝ) := hQmono huv.le
      exact ⟨hle.trans_lt hv.1, hu, huv.trans hv.2.2⟩)
    have hdist : rankDistribution m Q x = volume.real (A ∩ Ioo 0 m) := by
      unfold rankDistribution Measure.real
      rw [Measure.map_apply hQ (measurableSet_lt measurable_subtype_coe measurable_const)]
      change ((volume.restrict (Ioo 0 m)) A).toReal = _
      rw [Measure.restrict_apply hmA]
    change (∫ w, A.indicator (fun w => C w - x) w ∂M) = _
    rw [← hdist] at hae
    rw [integral_indicator hmA, Measure.restrict_restrict hmA]
    exact congrArg (fun μ : Measure ℝ => ∫ w, C w - x ∂μ) (Measure.restrict_congr_set hae)
  refine ⟨?_, ?_⟩
  · change Integrable (fun x => centerPrimitive C x (rankDistribution m Q x)) L
    simpa only [hcol] using hif.integral_prod_right
  have hi := integrable_sq_sub_unit M (f := fun w => (Q w : ℝ)) hQc hC
    (fun w => (Q w).property) hCunit
  have hi₁ := integrable_sq_sub_unit M (f := fun _ => 1) measurable_const hC
    (fun _ => by simp) hCunit
  have hswap := integral_integral_swap (f := fun w x => f (w, x)) hif
  simp only [hrow, hcol] at hswap
  rw [integral_div, integral_sub hi hi₁] at hswap
  unfold rankPenalty
  change (∫ w, ((Q w : ℝ) - C w) ^ 2 ∂M) = _
  change _ = (∫ x, centerPrimitive C x (rankDistribution m Q x) ∂L) at hswap
  linarith

private theorem centerPrimitive_convex (C : ℝ → ℝ) (hC : Monotone C) (m x : ℝ) :
    ConvexOn ℝ (Icc 0 m) (centerPrimitive C x) := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc 0 m) ?_
  intro a b c ha hc hab hbc
  have hb0 := ha.1.trans hab.le
  have hc0 := hb0.trans hbc.le
  have hprim (u : ℝ) (hu : 0 ≤ u) : centerPrimitive C x u = ∫ w in 0..u, C w - x := by
    rw [centerPrimitive, intervalIntegral.integral_of_le hu, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hi (u v : ℝ) : IntervalIntegrable (fun w => C w - x) volume u v :=
    (show Monotone fun w => C w - x from fun _ _ h => sub_le_sub_right (hC h) x).intervalIntegrable
  have hab' : centerPrimitive C x b - centerPrimitive C x a = ∫ w in a..b, C w - x := by
    rw [hprim b hb0, hprim a ha.1]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)]
  have hbc' : centerPrimitive C x c - centerPrimitive C x b = ∫ w in b..c, C w - x := by
    rw [hprim c hc0, hprim b hb0]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b c)]
  rw [hab', hbc']
  apply le_trans (b := C b - x)
  · apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on hab.le (hi a b) (intervalIntegrable_const (c := C b - x))
        (fun w hw => sub_le_sub_right (hC hw.2) x)
  · apply (le_div_iff₀ (sub_pos.mpr hbc)).mpr
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on hbc.le (intervalIntegrable_const (c := C b - x)) (hi b c)
        (fun w hw => sub_le_sub_right (hC hw.1) x)

private theorem rankDistribution_mem (m : ℝ) (hm : 0 ≤ m) (Q : ℝ → Level)
    (hQ : Measurable Q) (x : ℝ) : rankDistribution m Q x ∈ Icc 0 m := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hb := measureReal_mono (μ := (volume.restrict (Ioo 0 m)).map Q)
    (subset_univ {q : Level | (q : ℝ) < x})
  unfold rankDistribution
  convert hb using 1
  rw [Measure.real, Measure.map_apply hQ MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hm]

private theorem parisiFreeMeasure_mix (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    {μ ν : Paper.ParisiMeasure} (hμ : μ ∈ scalarFloor s) (hν : ν ∈ scalarFloor s)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    parisiFreeMeasure (parisiMix μ ν r) s =
      ENNReal.ofReal (1 - r) • parisiFreeMeasure μ s + ENNReal.ofReal r • parisiFreeMeasure ν s := by
  let A := ENNReal.ofReal s • Measure.dirac zeroOverlap
  have : IsFiniteMeasure A := Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply (Measure.add_right_inj A _ _).mp
  change A + parisiFreeMeasure (parisiMix μ ν r) s = _
  rw [root_add_parisiFreeMeasure _ s hs (parisiMix_mem_scalarFloor hμ hν hr),
    parisiMix_measure μ ν r hr, ← root_add_parisiFreeMeasure μ s hs hμ,
    ← root_add_parisiFreeMeasure ν s hs hν, smul_add, smul_add]
  change (ENNReal.ofReal (1 - r) • A + _) + (ENNReal.ofReal r • A + _) = _
  rw [add_add_add_comm, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hr.2) hr.1,
    sub_add_cancel, ENNReal.ofReal_one, one_smul]

private theorem rankPenalty_mix (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (C : ℝ → ℝ)
    (hC : Monotone C) (hunit : ∀ w, C w ∈ Icc (0 : ℝ) 1)
    {μ ν : Paper.ParisiMeasure} (hμ : μ ∈ scalarFloor s) (hν : ν ∈ scalarFloor s)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    rankPenalty (1 - s) C (parisiFreeQuantile (parisiMix μ ν r) s) ≤
      (1 - r) * rankPenalty (1 - s) C (parisiFreeQuantile μ s) +
        r * rankPenalty (1 - s) C (parisiFreeQuantile ν s) := by
  let A (ξ : Paper.ParisiMeasure) := rankDistribution (1 - s) (parisiFreeQuantile ξ s)
  have hA (ξ : Paper.ParisiMeasure) (x : ℝ) : A ξ x ∈ Icc 0 (1 - s) :=
    rankDistribution_mem _ (sub_nonneg.mpr hs.2) _ (parisiFreeQuantile_measurable ξ s) x
  have hMix (x : ℝ) : A (parisiMix μ ν r) x = (1 - r) * A μ x + r * A ν x := by
    dsimp only [A, rankDistribution]
    simp_rw [parisiFreeQuantile_printed_open_map]
    rw [parisiFreeMeasure_mix s hs hμ hν hr]
    simp only [Measure.real, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (parisiFreeMeasure μ s) _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (parisiFreeMeasure ν s) _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hr.2),
      ENNReal.toReal_ofReal hr.1]
  have hForm (ξ : Paper.ParisiMeasure) := rankPenalty_formula (1 - s) C (parisiFreeQuantile ξ s)
    hC.measurable hunit (parisiFreeQuantile_measurable ξ s) (parisiFreeQuantile_monotone ξ s)
  have hIntegral := integral_mono (hForm (parisiMix μ ν r)).1
    (((hForm μ).1.const_mul (1 - r)).add ((hForm ν).1.const_mul r)) (fun x => by
      change centerPrimitive C x (A (parisiMix μ ν r) x) ≤
        (1 - r) * centerPrimitive C x (A μ x) + r * centerPrimitive C x (A ν x)
      rw [hMix]
      simpa only [smul_eq_mul] using (centerPrimitive_convex C hC (1 - s) x).2
        (hA μ x) (hA ν x) (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r))
  simp only [Pi.add_apply] at hIntegral
  rw [integral_add ((hForm μ).1.const_mul (1 - r)) ((hForm ν).1.const_mul r),
    integral_const_mul, integral_const_mul] at hIntegral
  rw [(hForm (parisiMix μ ν r)).2, (hForm μ).2, (hForm ν).2]
  linarith

private def overlapPotential (D : Trial) (q : Level) : ℝ :=
  vectorOverlapDeficit (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

private theorem continuous_overlapPotential (D : Trial) : Continuous (overlapPotential D) :=
  (continuous_vectorOverlapDeficit D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).comp
    continuous_subtype_val

private theorem penalized_linearized (D : Trial) (hβ : D.β ≠ 0) (hρ : 0 < D.ρ)
    (C : ℝ → ℝ) (hC : Monotone C) (hCunit : ∀ w, C w ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ μ : Profile D.s, centerObjective D C D.profile ≤ centerObjective D C μ)
    (ν : Profile D.s) :
    (∫ w, overlapPotential D (freeQuantile D w) ∂freeRanks D.s) +
        rankPenalty (1 - D.s) C (freeQuantile D) / 2 ≤
      (∫ w, overlapPotential D (parisiFreeQuantile ν.val D.s w) ∂freeRanks D.s) +
        rankPenalty (1 - D.s) C (parisiFreeQuantile ν.val D.s) / 2 := by
  let μ := D.profile.val
  let G := overlapPotential D
  let P (ξ : Paper.ParisiMeasure) := rankPenalty (1 - D.s) C (parisiFreeQuantile ξ D.s)
  let J (ξ : Paper.ParisiMeasure) := ∫ w, G (parisiFreeQuantile ξ D.s w) ∂freeRanks D.s
  let F (r : ℝ) := fieldFunctional D.N D.β D.ρ D.s (parisiMix μ ν.val r)
  let k := fieldSpeed D.β D.ρ
  have hk : 0 < k := mul_pos (pow_pos D.positiveBeta 2) hρ
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨(floorBounds D).1, (floorBounds D).2.le⟩
  have hJ (ξ : Profile D.s) :
      (∫ q, G q ∂(ξ.val : Measure Level)) = D.s * G zeroOverlap + J ξ.val := by
    rw [integral_root_add_free ξ.val D.s hs ξ.property G (continuous_overlapPotential D),
      ← parisiFreeQuantile_printed_open_map ξ.val D.s]
    congr 1
    exact integral_map (parisiFreeQuantile_measurable ξ.val D.s).aemeasurable
      (continuous_overlapPotential D).aestronglyMeasurable
  let a := k / 4 * (P ν.val - P μ)
  let f (r : ℝ) := F r + r * a
  have hfmin (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : f 0 ≤ f r := by
    have h := hmin ⟨parisiMix μ ν.val r, parisiMix_mem_scalarFloor D.profile.property ν.property hr⟩
    change fieldFunctional D.N D.β D.ρ D.s μ + k / 4 * P μ ≤
      F r + k / 4 * P (parisiMix μ ν.val r) at h
    have hP := mul_le_mul_of_nonneg_left
      (rankPenalty_mix D.s hs C hC hCunit D.profile.property ν.property hr)
      (show 0 ≤ k / 4 by positivity)
    change k / 4 * P (parisiMix μ ν.val r) ≤ k / 4 * ((1 - r) * P μ + r * P ν.val) at hP
    dsimp only [f, a]
    rw [zero_mul, add_zero, show F 0 = fieldFunctional D.N D.β D.ρ D.s μ by simp [F]]
    nlinarith
  have hd := hasDerivWithinAt_vectorMeasureFunctional_mix_deficit D.positiveSize μ ν.val
    D.β (oldTime D) D.s hβ (oldTime_lt_one D hρ)
  change HasDerivWithinAt F (((1 - oldTime D) * D.β ^ 2) / 2 *
    ((∫ q, G q ∂(ν.val : Measure Level)) - ∫ q, G q ∂(D.profile.val : Measure Level)))
    (Icc (0 : ℝ) 1) 0 at hd
  rw [hJ ν, hJ D.profile, show (1 - oldTime D) * D.β ^ 2 / 2 = k / 2 by
    dsimp [oldTime, fieldSpeed, k]
    ring] at hd
  have hderiv : HasDerivWithinAt f (k / 2 * (J ν.val + P ν.val / 2 - (J μ + P μ / 2)))
      (Icc (0 : ℝ) 1) 0 := by
    have hd' : HasDerivWithinAt (fun r : ℝ => r * a) a (Icc (0 : ℝ) 1) 0 := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const a).hasDerivWithinAt
    have hsum := hd.add hd'
    change HasDerivWithinAt f _ _ _ at hsum
    convert hsum using 1
    dsimp only [a]
    ring
  have hIcc : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with r hr hr1
    exact ⟨le_of_lt hr, le_of_lt hr1⟩
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mp
    (hderiv.mono_of_mem_nhdsWithin hIcc)
  have hpos : 0 ≤ k / 2 * (J ν.val + P ν.val / 2 - (J μ + P μ / 2)) := by
    apply ge_of_tendsto hslope
    filter_upwards [self_mem_nhdsWithin, hIcc] with r hr hrc
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hfmin r hrc)) hr.le
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (show 0 < k / 2 by positivity)).mp hpos)

private theorem penalized_rank_contact (D : Trial) (hβ : D.β ≠ 0) (hρ : 0 < D.ρ)
    (C : ℝ → ℝ) (hC : Monotone C) (hCunit : ∀ w, C w ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ μ : Profile D.s, centerObjective D C D.profile ≤ centerObjective D C μ) :
    ∀ᵐ w ∂freeRanks D.s,
      2 * (freeQuantile D w : ℝ) - expectedSelfOverlap D (freeQuantile D w) = C w := by
  let M : Measure ℝ := volume.restrict (Ioo 0 (1 - D.s))
  let Q := freeQuantile D
  let E := expectedSelfOverlap D
  let G := overlapPotential D
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨(floorBounds D).1, (floorBounds D).2.le⟩
  have hQ : Measurable Q := parisiFreeQuantile_measurable D.profile.val D.s
  have hQmono : Monotone Q := parisiFreeQuantile_monotone D.profile.val D.s
  have hE : Monotone E := overlap_monotone D hβ hρ
  have hEunit (q : Level) : E q ∈ Icc (0 : ℝ) 1 :=
    vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  let Y (w : ℝ) : Level := ⟨(E (Q w) + C w) / 2,
    ⟨by linarith [(hEunit (Q w)).1, (hCunit w).1],
      by linarith [(hEunit (Q w)).2, (hCunit w).2]⟩⟩
  have hY : Measurable Y :=
    ((((overlap_continuous D).measurable.comp hQ).add hC.measurable).div_const 2).subtype_mk
  have hYmono : Monotone Y := by
    intro u v huv
    change (E (Q u) + C u) / 2 ≤ (E (Q v) + C v) / 2
    exact div_le_div_of_nonneg_right (add_le_add (hE (hQmono huv)) (hC huv)) (by norm_num)
  have hm : (M.map Y) univ = ENNReal.ofReal (1 - D.s) := by
    rw [Measure.map_apply hY MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  let ν : Profile D.s := ⟨profileOfFreeMeasure D.s (M.map Y) hs hm,
    profileOfFreeMeasure_mem_floor D.s (M.map Y) hs hm⟩
  let R := parisiFreeQuantile ν.val D.s
  have hR : Measurable R := parisiFreeQuantile_measurable ν.val D.s
  have hmap : M.map R = M.map Y := by
    change (volume.restrict (Ioo 0 (1 - D.s))).map (parisiFreeQuantile ν.val D.s) = _
    rw [parisiFreeQuantile_printed_open_map, profileOfFreeMeasure_free]
  have hPen : rankPenalty (1 - D.s) C R = rankPenalty (1 - D.s) C Y := by
    have hdist (x : ℝ) : rankDistribution (1 - D.s) R x = rankDistribution (1 - D.s) Y x :=
      congrArg (fun η : Measure Level => η.real {q : Level | (q : ℝ) < x}) hmap
    rw [(rankPenalty_formula _ C R hC.measurable hCunit hR
      (parisiFreeQuantile_monotone ν.val D.s)).2,
      (rankPenalty_formula _ C Y hC.measurable hCunit hY hYmono).2]
    simp only [hdist]
  have hG : Continuous G := continuous_overlapPotential D
  have hPot : (∫ w, G (R w) ∂M) = ∫ w, G (Y w) ∂M := by
    rw [← integral_map hR.aemeasurable hG.aestronglyMeasurable, hmap,
      integral_map hY.aemeasurable hG.aestronglyMeasurable]
  have hlin := penalized_linearized D hβ hρ C hC hCunit hmin ν
  change (∫ w, G (Q w) ∂M) + rankPenalty (1 - D.s) C Q / 2 ≤
    (∫ w, G (R w) ∂M) + rankPenalty (1 - D.s) C R / 2 at hlin
  rw [hPot, hPen] at hlin
  let H (X : ℝ → Level) (w : ℝ) := G (X w) + ((X w : ℝ) - C w) ^ 2 / 2
  have hGi (X : ℝ → Level) (hX : Measurable X) : Integrable (fun w => G (X w)) M :=
    (integrable_map_measure hG.aestronglyMeasurable hX.aemeasurable).mp
      (integrable_level G hG (M.map X))
  have hPi (X : ℝ → Level) (hX : Measurable X) :
      Integrable (fun w => ((X w : ℝ) - C w) ^ 2 / 2) M :=
    (integrable_sq_sub_unit M (measurable_subtype_coe.comp hX) hC.measurable
      (fun w => (X w).property) hCunit).div_const _
  have hHi (X : ℝ → Level) (hX : Measurable X) : Integrable (H X) M :=
    (hGi X hX).add (hPi X hX)
  have hInt (X : ℝ → Level) (hX : Measurable X) :
      (∫ w, H X w ∂M) = (∫ w, G (X w) ∂M) + rankPenalty (1 - D.s) C X / 2 := by
    unfold H
    rw [integral_add (hGi X hX) (hPi X hX), integral_div]
    rfl
  have hle : (∫ w, H Q w ∂M) ≤ ∫ w, H Y w ∂M := by
    rw [hInt Q hQ, hInt Y hY]
    exact hlin
  let d (w : ℝ) := ((Y w : ℝ) - Q w) ^ 2
  have hdi : Integrable d M := integrable_sq_sub_unit M
    (measurable_subtype_coe.comp hY) (measurable_subtype_coe.comp hQ)
    (fun w => (Y w).property) (fun w => (Q w).property)
  have hstep (w : ℝ) : H Y w ≤ H Q w - d w := by
    have ht := oldTime_lt_one D hρ
    have htaylor := vectorOverlapDeficit_taylor (n := D.N) D.profile.val D.β (oldTime D)
      D.s hβ ht (Q w) (Y w) (Q w).property (Y w).property
    rw [vectorMeanOverlapReal, projIcc_of_mem zero_le_one (Q w).property] at htaylor
    change G (Y w) ≤ G (Q w) + ((Q w : ℝ) - E (Q w)) * ((Y w : ℝ) - Q w) +
      ((Y w : ℝ) - Q w) ^ 2 / 2 at htaylor
    calc
      H Y w ≤ G (Q w) + ((Q w : ℝ) - E (Q w)) * ((Y w : ℝ) - Q w) +
          ((Y w : ℝ) - Q w) ^ 2 / 2 + ((Y w : ℝ) - C w) ^ 2 / 2 :=
        add_le_add htaylor le_rfl
      _ = H Q w - d w := by dsimp only [H, d, Y]; ring
  have hdiff := integral_mono (hHi Y hY) ((hHi Q hQ).sub hdi) hstep
  simp only [Pi.sub_apply] at hdiff
  rw [integral_sub (hHi Q hQ) hdi] at hdiff
  have hd0 (w : ℝ) : 0 ≤ d w := sq_nonneg _
  have hzero : (∫ w, d w ∂M) = 0 := by
    exact le_antisymm (by linarith) (integral_nonneg hd0)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hd0 hdi).mp hzero] with w hw
  have h := sq_eq_zero_iff.mp (show ((Y w : ℝ) - Q w) ^ 2 = 0 from hw)
  change (E (Q w) + C w) / 2 - (Q w : ℝ) = 0 at h
  change 2 * (Q w : ℝ) - E (Q w) = C w
  linarith

private theorem extend_center (s : ℝ) (C : ℝ → ℝ) (hC : IsCenter s C) :
    ∃ C' : ℝ → ℝ, Monotone C' ∧ (∀ w, C' w ∈ Icc (0 : ℝ) 1) ∧
      EqOn C' C (Ioo 0 (1 - s)) := by
  let C' (w : ℝ) := if w ≤ 0 then 0 else if w < 1 - s then C w else 1
  have hu (w : ℝ) : C' w ∈ Icc (0 : ℝ) 1 := by
    dsimp only [C']
    split_ifs with h₀ h₁
    · simp
    · exact hC.2.2 w ⟨lt_of_not_ge h₀, h₁⟩
    · simp
  refine ⟨C', ?_, hu, ?_⟩
  · intro u v huv
    by_cases h₀ : u ≤ 0
    · rw [show C' u = 0 by simp [C', h₀]]
      exact (hu v).1
    have hv₀ : 0 < v := (lt_of_not_ge h₀).trans_le huv
    by_cases h₁ : v < 1 - s
    · have hu₁ := huv.trans_lt h₁
      simpa only [C', ite_eq_right h₀, ite_eq_right (not_le.mpr hv₀), ite_eq_left hu₁, ite_eq_left h₁] using
        hC.2.1 ⟨lt_of_not_ge h₀, hu₁⟩ ⟨hv₀, h₁⟩ huv
    · rw [show C' v = 1 by simp [C', not_le.mpr hv₀, h₁]]
      exact (hu u).2
  · intro w hw
    simp [C', not_le.mpr hw.1, hw.2]

private theorem sourceTestDomain_positiveTime {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) : 0 < D.ρ := by
  have hd := h.2.2.2.2
  cases tag with
  | ordinary => exact hd.2.1
  | hard => exact (hd.1.2.1.trans hd.1.2.2.1).trans_le hd.2.1.1
  | middle => exact ((hd.1.2.1.trans hd.1.2.2.1).trans hd.1.2.2.2.1).trans_le hd.2.1.1

private theorem monotoneOn_gapInterpolation {A : Set ℝ} {f : ℝ → ℝ}
    (hA : IsCompact A) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (hf : MonotoneOn f A) :
    MonotoneOn (fun x => if x ∈ A then f x else
      f (sSup (A ∩ Iic x)) + (x - sSup (A ∩ Iic x)) / (sInf (A ∩ Ici x) - sSup (A ∩ Iic x)) *
        (f (sInf (A ∩ Ici x)) - f (sSup (A ∩ Iic x)))) (Icc (0 : ℝ) 1) := by
  let l := fun x => sSup (A ∩ Iic x)
  let r := fun x => sInf (A ∩ Ici x)
  let E := fun x => if x ∈ A then f x else f (l x) + (x - l x) / (r x - l x) * (f (r x) - f (l x))
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsGreatest (A ∩ Iic x) (l x) :=
    (hA.inter_right isClosed_Iic).isGreatest_sSup ⟨0, h₀, hx.1⟩
  have hr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsLeast (A ∩ Ici x) (r x) :=
    (hA.inter_right isClosed_Ici).isLeast_sInf ⟨1, h₁, hx.2⟩
  have hspan (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : f (l x) ≤ E x ∧ E x ≤ f (r x) := by
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    by_cases hxA : x ∈ A
    · simpa only [E, ite_eq_left hxA] using
        And.intro (hf hleft.1 hxA hleft.2) (hf hxA hright.1 hright.2)
    · have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
      have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
      have hratio : (x - l x) / (r x - l x) ≤ 1 :=
        div_le_one_of_le₀ (sub_le_sub_right hright.2 _) hden
      simp only [E, ite_eq_right hxA]
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hleft.2) hden) hf')
      · have hh := mul_le_mul_of_nonneg_right hratio hf'
        linarith
  change MonotoneOn E (Icc 0 1)
  intro x hx y hy hxy
  by_cases h : ∃ a ∈ A, a ∈ Icc x y
  · obtain ⟨a, ha, haxy⟩ := h
    have hxle : r x ≤ a := (hr x hx).2 ⟨ha, haxy.1⟩
    have hyle : a ≤ l y := (hl y hy).2 ⟨ha, haxy.2⟩
    exact (hspan x hx).2.trans ((hf (hr x hx).1.1 (hl y hy).1.1 (hxle.trans hyle)).trans
      (hspan y hy).1)
  · have hxA : x ∉ A := fun h' => h ⟨x, h', le_rfl, hxy⟩
    have hyA : y ∉ A := fun h' => h ⟨y, h', hxy, le_rfl⟩
    have hL : A ∩ Iic x = A ∩ Iic y := by
      refine le_antisymm (fun a ha => ⟨ha.1, ha.2.trans hxy⟩) ?_
      exact fun a ha => ⟨ha.1, le_of_not_ge (fun h' => h ⟨a, ha.1, h', ha.2⟩)⟩
    have hR : A ∩ Ici y = A ∩ Ici x := by
      refine le_antisymm (fun a ha => ⟨ha.1, hxy.trans ha.2⟩) ?_
      exact fun a ha => ⟨ha.1, le_of_not_ge (fun h' => h ⟨a, ha.1, ha.2, h'⟩)⟩
    have hl' : l x = l y := congrArg sSup hL
    have hr' : r y = r x := congrArg sInf hR
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
    have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
    simp only [E, ite_eq_right hxA, ite_eq_right hyA, ← hl', hr']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hden) hf')

private theorem anchorMean_monotoneOn (D : Trial) (hρ : 0 < D.ρ) :
    MonotoneOn (anchorMean D) (Icc (0 : ℝ) 1) := by
  have hmono : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β (oldTime D) D.s
      D.positiveBeta.ne' (by unfold oldTime; linarith)
  have hmem (q : Level) : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · rfl
  have hx₁ : x ≠ 1 := ne_of_lt (hxy.trans_le hy.2)
  have hy₀ : y ≠ 0 := ne_of_gt (hx.1.trans_lt hxy)
  by_cases h₀ : x = 0 <;> by_cases h₁ : y = 1
  · simp [anchorMean, h₀, h₁]
  · simp [anchorMean, h₀, h₁, hy₀, (hmem _).1]
  · simp [anchorMean, h₀, h₁, hx₁, (hmem _).2]
  · simpa only [anchorMean, ite_eq_right hx₁, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right hy₀] using
      hmono (monotone_projIcc (show (0 : ℝ) ≤ 1 by norm_num) hxy.le)

private theorem penalized_notMem_freeSupport_top (D : Trial) (C : ℝ → ℝ) (h : Penalized D C) :
    (1 : Level) ∉ freeSupport D := by
  obtain ⟨C', hC', hC'unit, heq⟩ := extend_center D.s C h.2.1
  have hobj (μ : Profile D.s) : centerObjective D C' μ = centerObjective D C μ := by
    unfold centerObjective
    congr 2
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo (0:ℝ) (1-D.s))] with w hw
    rw [heq hw]
  have hmin (μ : Profile D.s) : centerObjective D C' D.profile ≤ centerObjective D C' μ := by
    rw [hobj, hobj]
    exact h.2.2 μ
  have hcontact := penalized_rank_contact D D.positiveBeta.ne' h.1 C' hC' hC'unit hmin
  let f (q : Level) : ℝ := 2 * (q:ℝ) - expectedSelfOverlap D q
  have hf : Continuous f := (continuous_subtype_val.const_mul 2).sub (overlap_continuous D)
  let A := f ⁻¹' Iic 1
  have hA : IsClosed A := isClosed_Iic.preimage hf
  have hae : A ∈ ae (freeMeasure D) := by
    change ∀ᵐ q ∂freeMeasure D, q ∈ A
    change ∀ᵐ q ∂parisiFreeMeasure D.profile.val D.s, q ∈ A
    rw [← parisiFreeQuantile_printed_open_map D.profile.val D.s]
    apply (ae_map_iff (parisiFreeQuantile_measurable D.profile.val D.s).aemeasurable hA.measurableSet).mpr
    filter_upwards [hcontact] with w hw
    change f (freeQuantile D w) ≤ 1
    exact hw.trans_le (hC'unit w).2
  intro htop
  have hle : f 1 ≤ 1 := Measure.support_subset_of_isClosed hA hae htop
  have hlt := vectorMeanOverlap_one_lt_one D.positiveSize D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  change 2 * (1:ℝ) - expectedSelfOverlap D 1 ≤ 1 at hle
  change expectedSelfOverlap D 1 < 1 at hlt
  linarith

private theorem sourceTestDomain_no_top {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) : (1 : Level) ∉ freeSupport D := by
  have hd := h.2.2.2.2
  cases tag with
  | ordinary =>
    intro htop
    have h := (vector_free_support_contact D.positiveSize D.profile.val D.s (floorBounds D)
      D.profile.property D.β (oldTime D) D.s D.positiveBeta.ne' (oldTime_lt_one D hd.2.1)
      D.floorRange.1.le (fun μ hμ => hd.1 ⟨μ,hμ⟩) 1 htop).1
    exact (lt_irrefl (1:ℝ)) h
  | hard =>
    obtain ⟨μ,_,_,hmin⟩ := hd.2.2
    exact penalized_notMem_freeSupport_top D _ hmin
  | middle =>
    obtain ⟨_,μ,_,hmin⟩ := hd.2.2
    exact penalized_notMem_freeSupport_top D _ hmin

private theorem source_clock_regular {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) :
    Monotone (extendedMean D) ∧ ∃ L : ℝ≥0, LipschitzWith L (extendedMean D) := by
  have hρ := sourceTestDomain_positiveTime h
  have htop := sourceTestDomain_no_top h
  let A := clockAnchors D
  let A₀ := ((fun q : Level => (q:ℝ)) '' freeSupport D) ∪ {0}
  have hclosed : IsClosed (((fun q : Level => (q:ℝ)) '' freeSupport D)) :=
    ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedMap_subtype_val _
      (freeMeasure D).isClosed_support)
  have hsub₀ : A₀ ⊆ Icc (0:ℝ) 1 := by
    rintro x (⟨q,_,rfl⟩ | hx)
    · exact q.property
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact ⟨le_rfl,zero_le_one⟩
  have hcomp₀ : IsCompact A₀ := isCompact_Icc.of_isClosed_subset (hclosed.union isClosed_singleton) hsub₀
  have hAeq : A = A₀ ∪ {1} := by
    ext x
    simp only [A, A₀, clockAnchors, mem_union, mem_insert_iff]
    exact or_assoc.symm
  have hsub : A ⊆ Icc (0:ℝ) 1 := by
    rw [hAeq]
    exact union_subset hsub₀ (singleton_subset_iff.mpr ⟨zero_le_one,le_rfl⟩)
  have hcomp : IsCompact A := by rw [hAeq]; exact hcomp₀.union isCompact_singleton
  have h₀ : 0 ∈ A := by simp [A, clockAnchors]
  have h₁ : 1 ∈ A := by simp [A, clockAnchors]
  have ha₀ : 0 ∈ A₀ := by simp [A₀]
  have hgreat := hcomp₀.isGreatest_sSup ⟨0,ha₀⟩
  let c := sSup A₀
  have hc : c < 1 := by
    have hh := hsub₀ hgreat.1
    refine lt_of_le_of_ne hh.2 ?_
    intro hc
    have hbad : (1:ℝ) ∈ A₀ := hc ▸ hgreat.1
    rcases hbad with ⟨q,hq,hqval⟩ | hq
    · have he : q = 1 := Subtype.ext hqval
      exact htop (he ▸ hq)
    · norm_num at hq
  let e := vectorMeanOverlapReal (n:=D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  obtain ⟨L,hL⟩ := exists_lipschitz_vectorMeanOverlapReal (n:=D.N) D.profile.val D.β (oldTime D)
    D.s D.positiveBeta.ne' (oldTime_lt_one D hρ)
  have he (x : ℝ) (hx : x ∈ A₀) : anchorMean D x = e x := by
    have hxc : x ≤ c := hgreat.2 hx
    have hx₁ : x ≠ 1 := (hxc.trans_lt hc).ne
    by_cases hx₀ : x = 0
    · subst x
      simp only [anchorMean, ite_eq_right hx₁, ite_true, e, vectorMeanOverlapReal,
        projIcc_of_mem zero_le_one (hsub₀ ha₀)]
      exact (vectorMeanOverlap_zero _ _ _ _ _).symm
    · simp only [anchorMean, ite_eq_right hx₁, ite_eq_right hx₀, e, vectorMeanOverlapReal, expectedSelfOverlap]
  let C : ℝ := (L:ℝ) + (1-c)⁻¹
  have hC : 0 ≤ C := add_nonneg L.coe_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hc.le))
  have hline : MonotoneOn (fun x : ℝ => C*x - anchorMean D x) A := by
    intro x hx y hy hxy
    rw [hAeq] at hx hy
    rcases hy with hy | hy
    · have hyc : y ≤ c := hgreat.2 hy
      have hx₀ : x ∈ A₀ := hx.resolve_right (fun h => (hxy.trans_lt (hyc.trans_lt hc)).ne h)
      have hh := hL.norm_sub_le y x
      change ‖e y - e x‖ ≤ (L:ℝ) * ‖y-x‖ at hh
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hh
      have hb := (le_abs_self _).trans hh
      rw [← he x hx₀, ← he y hy] at hb
      have hm := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (inv_nonneg.mpr (sub_nonneg.mpr hc.le)) : (L:ℝ) ≤ C) (sub_nonneg.mpr hxy)
      linarith
    · rcases Set.mem_singleton_iff.mp hy with rfl
      rcases hx with hx | hx
      · have hxc : x ≤ c := hgreat.2 hx
        have hlow : 0 ≤ anchorMean D x := by
          rw [he x hx]
          exact (vectorMeanOverlapReal_nonneg_le_one _ _ _ _ _ _).1
        have h₁' : anchorMean D 1 = 1 := by simp [anchorMean]
        have hc' : 0 < 1-c := sub_pos.mpr hc
        have hsmall : 1 ≤ (1-c)⁻¹*(1-x) := by
          calc
            1 = (1-c)⁻¹ * (1-c) := (inv_mul_cancel₀ hc'.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hxc _) (inv_nonneg.mpr hc'.le)
        have hlarge := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left L.coe_nonneg : (1-c)⁻¹ ≤ C) (sub_nonneg.mpr hxy)
        change C*x - anchorMean D x ≤ C*1 - anchorMean D 1
        rw [h₁']
        linarith
      · rcases Set.mem_singleton_iff.mp hx with rfl
        rfl
  have hmono := monotoneOn_gapInterpolation hcomp h₀ h₁ ((anchorMean_monotoneOn D hρ).mono hsub)
  have hMono : Monotone (extendedMean D) := fun q r hqr => hmono q.property r.property hqr
  have hupper := monotoneOn_gapInterpolation hcomp h₀ h₁ hline
  have hid (x : Level) :
      (if (x:ℝ) ∈ A then C*(x:ℝ) - anchorMean D x else
        let l := sSup (A ∩ Iic (x:ℝ))
        let r := sInf (A ∩ Ici (x:ℝ))
        (C*l - anchorMean D l) + ((x:ℝ)-l)/(r-l) * ((C*r - anchorMean D r) - (C*l - anchorMean D l))) =
      C*(x:ℝ) - extendedMean D x := by
    unfold extendedMean
    change (if (x:ℝ) ∈ A then _ else _) = C*(x:ℝ) - (if (x:ℝ) ∈ A then _ else _)
    by_cases hx : (x:ℝ) ∈ A
    · simp only [ite_eq_left hx]
    · simp only [ite_eq_right hx]
      let l := sSup (A ∩ Iic (x:ℝ))
      let r := sInf (A ∩ Ici (x:ℝ))
      have hl := (hcomp.inter_right isClosed_Iic).isGreatest_sSup ⟨0,h₀,x.property.1⟩
      have hr := (hcomp.inter_right isClosed_Ici).isLeast_sInf ⟨1,h₁,x.property.2⟩
      have hlt : l < r := by
        have hl' : l < (x:ℝ) := lt_of_le_of_ne hl.1.2 (fun he => hx (he ▸ hl.1.1))
        exact hl'.trans_le hr.1.2
      change (C*l - anchorMean D l) + ((x:ℝ)-l)/(r-l) * ((C*r - anchorMean D r) - (C*l - anchorMean D l)) =
        C*(x:ℝ) - (anchorMean D l + ((x:ℝ)-l)/(r-l)*(anchorMean D r-anchorMean D l))
      field_simp [(sub_pos.mpr hlt).ne']
      ring
  have hd (x y : Level) (hxy : x ≤ y) :
      dist (extendedMean D y) (extendedMean D x) ≤ C * dist y x := by
    have h := hupper x.property y.property hxy
    dsimp only at h
    rw [hid x, hid y] at h
    change |extendedMean D y - extendedMean D x| ≤ C * |(y:ℝ)-(x:ℝ)|
    rw [abs_of_nonneg (sub_nonneg.mpr (hMono hxy)),
      abs_of_nonneg (sub_nonneg.mpr (show (x:ℝ) ≤ (y:ℝ) from hxy))]
    linarith
  refine ⟨hMono, ⟨⟨C,hC⟩, lipschitzWith_iff_dist_le_mul.mpr ?_⟩⟩
  intro x y
  rcases le_total y x with hxy | hyx
  · exact hd y x hxy
  · rw [dist_comm x y, dist_comm (extendedMean D x) (extendedMean D y)]
    exact hd x y hyx

end ClockRegularity

private theorem sourceMesh_level_eq {k : ℕ} (G : OriginalTree k) (j : ℕ) :
    ((sourceMesh G).tree G j).level = G.level := by
  funext d
  change (sourceMesh G).round j (G.level d) = G.level d
  by_cases hd : d ≤ G.depth
  · exact (sourceMesh G).retain j _ ⟨⟨d,Nat.lt_succ_of_le hd⟩,rfl⟩
  · have hz : G.level d = 0 := le_antisymm
      (G.schedule.2.2 ▸ G.schedule.1 (Nat.le_of_not_ge hd)) (G.level d).property.1
    rw [hz, (sourceMesh G).zero]

set_option maxHeartbeats 1600000 in
private theorem profileMoment_increment_bound
    (D : Trial) (hM : Monotone (extendedMean D)) {L : ℝ≥0}
    (hL : LipschitzWith L (extendedMean D))
    {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j x y, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 →
      |profileMoment D H ζ color P j y - profileMoment D H ζ color P j x| ≤ C*|y-x| := by
  let m := (D.N - 1) + 2
  let G := H.original
  let M := sourceMesh G
  let R (j : ℕ) (x : ℝ) := M.row (twoProbeRow D (sourceAxis ζ color x)) j
  have hR (j : ℕ) (x : ℝ) : AdmissibleRow (R j x) :=
    SKUpper.admissible_rounded _ (twoProbeRow_admissible D (sourceAxis ζ color x) hM hL) M j
  let Wb : CascadeRow m := ⟨D.profile.val,D.s,bondGain D color,0,fun _ _ => 0⟩
  let Wf : CascadeRow m := ⟨D.profile.val,D.s,0,0,fieldGain D color⟩
  have hWb : AdmissibleRow Wb := ⟨(hR 0 0).1,D.profile.property,bondGain_nonneg D color,
    fun _ => ⟨rfl,monotone_const,0,LipschitzWith.const _⟩⟩
  have hWf : AdmissibleRow Wf := by
    refine ⟨(hR 0 0).1,D.profile.property,fun _ => le_rfl,fun i => ⟨?_, fieldGain_mono D color hM i,?_⟩⟩
    · simp [Wf, fieldGain, extendedMean_zero]
    · change ∃ K : ℝ≥0, LipschitzWith K (fieldGain D color i)
      unfold fieldGain
      split_ifs <;> first
        | exact ⟨0,LipschitzWith.const _⟩
        | exact ⟨_, (lipschitzWith_smul (β := ℝ) (incidentVariance D)).comp hL⟩
  let F (z : PathRecord m G.tree) := P (fun i => spinAt (E := PathFields m) (G.labels i) z)
  have hF : Measurable F := (Measurable.of_discrete (f := P)).comp
    (Measurable.of_eval fun i => measurable_observationLeafSpin G.tree (G.labels i))
  obtain ⟨B, hB⟩ := (Set.finite_range fun σ : Fin k → SourceSpin D => |P σ|).bddAbove
  let B₀ := max 0 B
  have hBF (z : PathRecord m G.tree) : |F z| ≤ B₀ :=
    (hB ⟨_,rfl⟩).trans (le_max_right _ _)
  have hspin (t : ℝ) (z : Couplings m × PathRecord m G.tree) (w : Couplings m × PathNoise m G.tree) :
      F (addPathRecord G.tree t (z,w)).2 = F z.2 := by
    apply congrArg P
    funext i
    exact spinAt_combineRecord _ _ _ _ _
  obtain ⟨Cb,hCb,hcompb⟩ := pathMoment_clock_bond_comparison Wb hWb G.level G.tree G.schedule.1
    G.schedule.2.1 G.schedule.2.2 rfl F hF B₀ (le_max_left _ _) hBF hspin
  obtain ⟨Cf,hCf,hcompf⟩ := pathMoment_clock_bond_comparison Wf hWf G.level G.tree G.schedule.1
    G.schedule.2.1 G.schedule.2.2 rfl F hF B₀ (le_max_left _ _) hBF hspin

  let R₀ := twoProbeRow D (sourceAxis ζ color 0)
  let R₁ := twoProbeRow D (sourceAxis ζ color 1)
  let Q : CascadeRow m := {R₀ with clock := R₁.clock}
  have hR₀ := twoProbeRow_admissible D (sourceAxis ζ color 0) hM hL
  have hR₁ := twoProbeRow_admissible D (sourceAxis ζ color 1) hM hL
  have hQ : AdmissibleRow Q := ⟨hR₀.1,hR₀.2.1,hR₀.2.2.1,hR₁.2.2.2⟩
  let A (j : ℕ) := M.row Q j
  have hA (j : ℕ) : AdmissibleRow (A j) := SKUpper.admissible_rounded Q hQ M j
  obtain ⟨Z₀,hZ₀⟩ := (rounded_root_value Q hQ M).bddAbove_range
  have hZ₀' (j : ℕ) : rootNormalizer (A j) ≤ Z₀ := hZ₀ ⟨j,rfl⟩
  have hPos (R : CascadeRow m) (hR : AdmissibleRow R) : 0 ≤ rootNormalizer R :=
    (rowRoot_integrable_of_admissible R hR).1.2.le
  have hZ₀nn : 0 ≤ Z₀ := (hPos _ (hA 0)).trans (hZ₀' 0)
  obtain ⟨C₁,hC₁,hcomp₁⟩ := pathMoment_clock_bond_comparison Wb hWb G.level G.tree G.schedule.1
    G.schedule.2.1 G.schedule.2.2 rfl (fun _ => 1) measurable_const 1 zero_le_one
    (by simp) (by simp)
  obtain ⟨C₂,hC₂,hcomp₂⟩ := pathMoment_clock_bond_comparison Wf hWf G.level G.tree G.schedule.1
    G.schedule.2.1 G.schedule.2.2 rfl (fun _ => 1) measurable_const 1 zero_le_one
    (by simp) (by simp)
  have hroot (R : CascadeRow m) (hR : AdmissibleRow R) :
      pathMoment R hR G.level G.tree (fun _ => 1) = rootNormalizer R := by
    simpa only [pathMoment, mul_one] using
      integral_path_weight R hR G.level G.tree G.schedule.1 G.schedule.2.1 G.schedule.2.2
  have hcap (a b C t : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C) (ht : t ^ 2 ≤ 1)
      (h : |b-a| ≤ C*t^2*a) : b ≤ (1+C)*a := by
    have hba := (le_abs_self _).trans h
    have hta := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC) ha
    linarith
  let Bz := (1+C₂)*((1+C₁)*Z₀)
  have hBz : 0 ≤ Bz := by dsimp only [Bz]; positivity
  have hZ (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : rootNormalizer (R j x) ≤ Bz := by
    let U : CascadeRow m := {R j x with clock := (A j).clock}
    have hU : AdmissibleRow U := ⟨(hR j x).1,(hR j x).2.1,(hR j x).2.2.1,(hA j).2.2.2⟩
    let u := Real.sqrt x
    let v := Real.sqrt (1-x)
    have hu₂ : u^2 = x := Real.sq_sqrt hx.1
    have hv₂ : v^2 = 1-x := Real.sq_sqrt (sub_nonneg.mpr hx.2)
    have hu : |u| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt hx.2).trans_eq Real.sqrt_one
    have hv : |v| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt (sub_le_self (1:ℝ) hx.1)).trans_eq Real.sqrt_one
    have hb := hcomp₁ (A j) U (hA j) hU u hu
      (fun i q => by change (A j).clock i q = (A j).clock i q + u^2*0; ring)
      (fun e => by
        change (twoProbeRow D (sourceAxis ζ color x)).bondVar e =
          (twoProbeRow D (sourceAxis ζ color 0)).bondVar e + u^2 * bondGain D color e
        rw [hu₂]
        simpa only [sub_zero] using source_row_bond_gain D ζ color (x := 0) (by norm_num) hx e)
      rfl rfl rfl
    have hf := hcomp₂ U (R j x) hU (hR j x) v hv
      (fun i q => by rw [hv₂]; exact source_row_clock_gain D ζ color hx (by norm_num) i q)
      (fun e => by change (R j x).bondVar e = (R j x).bondVar e + v^2*0; ring) rfl rfl rfl
    simp only [hroot] at hb hf
    exact (hcap _ _ _ _ (hPos _ hU) hC₂ (hv₂.trans_le (sub_le_self _ hx.1)) hf).trans
      (mul_le_mul_of_nonneg_left
        ((hcap _ _ _ _ (hPos _ (hA j)) hC₁ (hu₂.trans_le hx.2) hb).trans
          (mul_le_mul_of_nonneg_left (hZ₀' j) (by positivity))) (by positivity))
  have hEq (j : ℕ) (x : ℝ) :
      pathMoment (R j x) (hR j x) G.level G.tree F = profileMoment D H ζ color P j x := by
    rw [pathMoment, path_weight_integral (R j x) (hR j x) G.level G.schedule.1 G.tree F hF]
    dsimp only [profileMoment, rowTestValue]
    rw [sourceMesh_level_eq]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    apply congrArg P
    funext i
    exact spinAt_mapRecord _ _ _ _
  let C := (Cb+Cf)*Bz
  have horder (j : ℕ) (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
      |profileMoment D H ζ color P j y - profileMoment D H ζ color P j x| ≤ C*|y-x| := by
    let U : CascadeRow m := {R j y with clock := (R j x).clock}
    have hU : AdmissibleRow U := ⟨(hR j y).1,(hR j y).2.1,(hR j y).2.2.1,(hR j x).2.2.2⟩
    let t := Real.sqrt (y-x)
    have ht₂ : t^2 = y-x := Real.sq_sqrt (sub_nonneg.mpr hxy)
    have ht : |t| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt (show y-x ≤ 1 by linarith [hy.2,hx.1])).trans_eq Real.sqrt_one
    have hb := hcompb (R j x) U (hR j x) hU t ht
      (fun i q => by change (R j x).clock i q = (R j x).clock i q + t^2*0; ring)
      (fun e => by rw [ht₂]; exact source_row_bond_gain D ζ color hx hy e)
      rfl rfl rfl
    have hf := hcompf (R j y) U (hR j y) hU t ht
      (fun i q => by rw [ht₂]; exact source_row_clock_gain D ζ color hx hy i q)
      (fun e => by change (R j y).bondVar e = (R j y).bondVar e + t^2*0; ring)
      rfl rfl rfl
    rw [hEq, ht₂] at hb hf
    let u := pathMoment U hU G.level G.tree F
    let f (x : ℝ) := profileMoment D H ζ color P j x
    change |f y - f x| ≤ C*|y-x|
    rw [show f y - f x = (f y-u) + (u-f x) by ring, abs_of_nonneg (sub_nonneg.mpr hxy)]
    apply (abs_add_le _ _).trans
    rw [abs_sub_comm (f y) u]
    have hxZ := hZ j x hx
    have hyZ := hZ j y hy
    calc
      _ ≤ Cf*(y-x)*rootNormalizer (R j y) + Cb*(y-x)*rootNormalizer (R j x) := add_le_add hf hb
      _ ≤ Cf*(y-x)*Bz + Cb*(y-x)*Bz := add_le_add
        (mul_le_mul_of_nonneg_left hyZ (mul_nonneg hCf (sub_nonneg.mpr hxy)))
        (mul_le_mul_of_nonneg_left hxZ (mul_nonneg hCb (sub_nonneg.mpr hxy)))
      _ = C*(y-x) := by dsimp only [C]; ring
  refine ⟨C, mul_nonneg (add_nonneg hCb hCf) hBz, fun j x y hx hy => ?_⟩
  rcases le_total x y with h | h
  · exact horder j x y hx hy h
  · rw [abs_sub_comm (profileMoment D H ζ color P j y), abs_sub_comm y x]
    exact horder j y x hy hx h

public theorem main : SKUpper.Marked.FiniteProfileScoreBoundV3 := by
  intro D K tag h k H hk ζ color P
  obtain ⟨hmono,L,hLip⟩ := source_clock_regular h
  obtain ⟨C,hC,hbound⟩ := profileMoment_increment_bound D hmono hLip H ζ color P
  exact ⟨C, fun j x hx => norm_derivWithin_unit_le hC
    (fun u hu v hv => hbound j u v hu hv) hx⟩

end SKUpper.W.K_marked_finite_profile_score_bound_27f2e0cdf700
