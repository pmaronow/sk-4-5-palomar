module
public import SKUpper.Definitions.Local.IV.ActualCurvature
public import FRSB.JetMomentContinuity
public import QuantitativeFollowup.ScalarRootStrictness
public import QuantitativePaper.UniformScalarRootGrowthBrownianWindow

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SKUpper

private theorem nativeScalarDriftBound (d : ℝ) (hd : 0 ≤ d) (μ : Paper.ParisiMeasure)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (ω : Paper.BrownianSample) :
    |FRSB.optimalStateReal (Real.sqrt d) μ ω p -
      Real.sqrt d * Paper.canonicalBrownian p.toNNReal ω| ≤ d * p := by
  have state := FRSB.optimalState_integral_equation (Real.sqrt d) μ ω hp
  rw [Real.sq_sqrt hd] at state
  rw [state, add_sub_cancel_left]
  have integralBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := p) (C := d)
    (f := fun s => d * FRSB.alpha μ s * FRSB.M (Real.sqrt d) μ s ω) (by
      intro s _
      have jetBound : ‖FRSB.M (Real.sqrt d) μ s ω‖ ≤ 1 := by
        simpa only [FRSB.M, FRSB.jetProcess, FRSB.parisiSpatialJet_one] using
          Paper.norm_parisiGradient_le_one (Real.sqrt d) μ
            (s, FRSB.optimalStateReal (Real.sqrt d) μ ω s)
      have cdfBound : ‖d * FRSB.alpha μ s‖ ≤ d := by
        change ‖d * Paper.parisiCDF μ s‖ ≤ d
        rw [Real.norm_of_nonneg (mul_nonneg hd (Paper.parisiCDF_nonneg μ s))]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (Paper.parisiCDF_le_one μ s) hd
      rw [norm_mul]
      simpa only [mul_one] using mul_le_mul cdfBound jetBound (norm_nonneg _) hd)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hp.1] using integralBound

theorem actualCurvatureThirdMomentLowerV2 :
    ∀ β : ℝ, 1 < β → ∃ L : ℝ, 0 < L ∧
      ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ μ : Paper.ParisiMeasure,
        ∀ p ∈ Icc (0 : ℝ) (1 / (64 * β ^ 2)), L * p ≤ actualScalarCurvatureA d μ p := by
  intro β hβ
  let ell : ℝ := 2 * Real.exp (-5 - 4 * β ^ 2) * (3 * β / 8)
  have hβpos : 0 < β := lt_trans zero_lt_one hβ
  have hell : 0 < ell := by
    dsimp [ell]
    positivity
  refine ⟨QuantitativePaper.scalarBrownianWindowProbability * ell ^ 2,
    mul_pos QuantitativePaper.scalarBrownianWindowProbability_pos (pow_pos hell _), ?_⟩
  intro d hd μ p hp
  by_cases hpzero : p = 0
  · subst p
    rw [mul_zero]
    exact integral_nonneg fun _ => sq_nonneg _
  have hppos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hpzero)
  have hβsq : 1 ≤ β ^ 2 := by
    have h := (sq_le_sq₀ zero_le_one hβpos.le).mpr hβ.le
    simpa only [one_pow] using h
  have hdpos : 0 < d := (by positivity : 0 < β ^ 2 / 2).trans_le hd.1
  have hθpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have hθlo : β / 2 ≤ Real.sqrt d := by
    apply (sq_le_sq₀ (by positivity) hθpos.le).mp
    rw [Real.sq_sqrt hdpos.le]
    linarith only [hd.1, sq_nonneg β]
  have hθhi : Real.sqrt d ≤ β := by
    simpa only [Real.sqrt_sq hβpos.le] using Real.sqrt_le_sqrt hd.2
  have hpunit : p ∈ Icc (0 : ℝ) 1 := by
    refine ⟨hp.1, hp.2.trans ?_⟩
    exact (div_le_one (by positivity : 0 < 64 * β ^ 2)).mpr (by linarith only [hβsq])
  have hpsqrt : 0 < Real.sqrt p := Real.sqrt_pos.mpr hppos
  have hβsqrt : β * Real.sqrt p ≤ 1 / 8 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 64 * β ^ 2)).mp hp.2
    apply (sq_le_sq₀ (mul_nonneg hβpos.le hpsqrt.le) (by norm_num)).mp
    rw [mul_pow, Real.sq_sqrt hp.1]
    nlinarith only [hmul]
  have hdrift : d * p ≤ (β / 8) * Real.sqrt p := by
    calc
      d * p ≤ β ^ 2 * p := mul_le_mul_of_nonneg_right hd.2 hp.1
      _ = (β * Real.sqrt p) * (β * Real.sqrt p) := by
        rw [← sq, mul_pow, Real.sq_sqrt hp.1]
      _ ≤ (1 / 8) * (β * Real.sqrt p) :=
        mul_le_mul_of_nonneg_right hβsqrt (mul_nonneg hβpos.le hpsqrt.le)
      _ = (β / 8) * Real.sqrt p := by ring
  let window : Set Paper.BrownianSample :=
    {ω | Paper.canonicalBrownian p.toNNReal ω / Real.sqrt p ∈ Icc (1 : ℝ) 2}
  have hwindow : MeasurableSet window := measurableSet_Icc.preimage
    ((Paper.measurable_canonicalBrownian p.toNNReal).div_const (Real.sqrt p))
  have hjet : Integrable (fun ω => FRSB.D (Real.sqrt d) μ p ω ^ 2)
      Paper.canonicalBrownianMeasure :=
    FRSB.integrable_jetProcess_pow _ hθpos.ne' μ 2 2 hpunit
  have pointwise (ω : Paper.BrownianSample) :
      window.indicator (fun _ => ell ^ 2 * p) ω ≤ FRSB.D (Real.sqrt d) μ p ω ^ 2 := by
    by_cases hω : ω ∈ window
    · rw [indicator_of_mem hω]
      have hW := (show Paper.canonicalBrownian p.toNNReal ω / Real.sqrt p ∈
        Icc (1 : ℝ) 2 from hω)
      have hWlo : Real.sqrt p ≤ Paper.canonicalBrownian p.toNNReal ω := by
        simpa only [one_mul] using (le_div_iff₀ hpsqrt).mp hW.1
      have hWhi := (div_le_iff₀ hpsqrt).mp hW.2
      let x := FRSB.optimalStateReal (Real.sqrt d) μ ω p
      have hshift : |x - Real.sqrt d * Paper.canonicalBrownian p.toNNReal ω| ≤ d * p :=
        nativeScalarDriftBound d hdpos.le μ p hpunit ω
      rw [abs_le] at hshift
      have hlo : (3 * β / 8) * Real.sqrt p ≤ x := by
        have hproduct := mul_le_mul hθlo hWlo hpsqrt.le hθpos.le
        linarith only [hdrift, hproduct, hshift.1]
      have hxhi : x ≤ (17 * β / 8) * Real.sqrt p := by
        have hproduct := mul_le_mul hθhi hWhi (hpsqrt.le.trans hWlo) hβpos.le
        linarith only [hdrift, hproduct, hshift.2]
      have hxnonneg : 0 ≤ x := (by positivity : 0 ≤ (3 * β / 8) * Real.sqrt p).trans hlo
      have hxsmall : x ≤ 17 / 64 := by linarith only [hxhi, hβsqrt]
      have hxunit : x ≤ 1 := hxsmall.trans (by norm_num)
      have hxsq : x ^ 2 ≤ 1 := by
        simpa only [one_pow] using (sq_le_sq₀ hxnonneg zero_le_one).mpr hxunit
      have htime : d * (1 - p) ≤ β ^ 2 := by
        calc
          d * (1 - p) ≤ d := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left
              (sub_le_self 1 hp.1) hdpos.le
          _ ≤ β ^ 2 := hd.2
      have hExp : Real.exp (-5 - 4 * β ^ 2) ≤ Real.exp (-4 - 4 * (d * (1 - p)) - x ^ 2) :=
        Real.exp_le_exp.mpr (by linarith only [htime, hxsq])
      have hbar := QuantitativeFollowup.thirdDerivativeBarrier_actual (Real.sqrt d)
        hθpos.ne' μ p x hpunit hxnonneg
      rw [Real.sq_sqrt hdpos.le, FRSB.backwardD_eq_spatialJet] at hbar
      change QuantitativeFollowup.thirdDerivativeBarrier (d * (1 - p), x) ≤
        -FRSB.D (Real.sqrt d) μ p ω at hbar
      have hbound : ell * Real.sqrt p ≤ -FRSB.D (Real.sqrt d) μ p ω := by
        calc
          ell * Real.sqrt p = 2 * (Real.exp (-5 - 4 * β ^ 2) * ((3 * β / 8) * Real.sqrt p)) := by
            dsimp only [ell]
            ring
          _ ≤ 2 * (Real.exp (-4 - 4 * (d * (1 - p)) - x ^ 2) * x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hExp hlo (by positivity)
              (Real.exp_nonneg _)) (by norm_num)
          _ = QuantitativeFollowup.thirdDerivativeBarrier (d * (1 - p), x) := by
            rw [show -4 - 4 * (d * (1 - p)) - x ^ 2 =
              (-4) + (-4 * (d * (1 - p))) + (-(x ^ 2)) by ring, Real.exp_add, Real.exp_add]
            unfold QuantitativeFollowup.thirdDerivativeBarrier
            ring
          _ ≤ -FRSB.D (Real.sqrt d) μ p ω := hbar
      have hpositive : 0 ≤ ell * Real.sqrt p := mul_nonneg hell.le hpsqrt.le
      have hsquared := (sq_le_sq₀ hpositive (hpositive.trans hbound)).mpr hbound
      simpa only [mul_pow, Real.sq_sqrt hp.1, neg_sq] using hsquared
    · rw [indicator_of_notMem hω]
      exact sq_nonneg _
  have hint := integral_mono ((integrable_const (ell ^ 2 * p)).indicator hwindow) hjet pointwise
  rw [integral_indicator hwindow, integral_const] at hint
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hint
  change Paper.canonicalBrownianMeasure.real window * (ell ^ 2 * p) ≤
    actualScalarCurvatureA d μ p at hint
  rw [QuantitativePaper.scalarBrownianWindow_probability p hppos] at hint
  simpa only [mul_assoc] using hint

end SKUpper
