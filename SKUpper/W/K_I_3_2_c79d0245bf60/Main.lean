module
public import SKUpper.Statements.I.ScalarReferenceComparison

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology NNReal

namespace SKUpper

private def scalarLogCoshRemainder (y u : ℝ) : ℝ :=
  Real.log (Real.cosh (y + u)) - Real.log (Real.cosh y) - Real.tanh y * u

private theorem scalarLogCoshRemainder_lower (y u M : ℝ)
    (hM : |y| + |u| ≤ M) :
    0 ≤ scalarLogCoshRemainder y u ∧
      u ^ 2 / (2 * Real.cosh M ^ 2) ≤ scalarLogCoshRemainder y u := by
  let f : ℝ → ℝ := fun x => Real.log (Real.cosh x)
  have hfirst : deriv f = Real.tanh := by
    funext x
    simpa only [f, Real.tanh_eq_sinh_div_cosh] using (Paper.hasDerivAt_log_cosh x).deriv
  have hsecond (x : ℝ) : iteratedDeriv 2 f x = 1 - Real.tanh x ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one,
      hfirst, Paper.deriv_tanh]
    norm_num
    have hh := Paper.tanh_sq_add_sech_sq x
    nlinarith
  by_cases hu : u = 0
  · subst u
    simp [scalarLogCoshRemainder, f]
  · have hxy : y ≠ y + u := by
      intro h
      apply hu
      linarith
    have hf : ContDiff ℝ 2 f := by
      dsimp [f]
      exact Real.contDiff_cosh.log (fun x => (Real.cosh_pos x).ne')
    obtain ⟨ξ, hξ, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := f) (x := y + u) (x₀ := y) (n := 1) hxy hf.contDiffOn
    have hpoly : taylorWithinEval f 1 (uIcc y (y + u)) y (y + u) =
        f y + Real.tanh y * u := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval]
      have hucc : y ∈ uIcc y (y + u) := by simp
      have hfy : ContDiffAt ℝ 1 f y := hf.contDiffAt.of_le (by norm_num)
      have hD : iteratedDerivWithin 1 f (uIcc y (y + u)) y = Real.tanh y := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
          hfy hucc]
        rw [iteratedDeriv_one, hfirst]
      simp [hD, mul_comm]
    have hrem : scalarLogCoshRemainder y u =
        iteratedDeriv 2 f ξ * u ^ 2 / 2 := by
      calc
        scalarLogCoshRemainder y u = f (y + u) - (f y + Real.tanh y * u) := by
          simp [scalarLogCoshRemainder, f]
          ring
        _ = f (y + u) - taylorWithinEval f 1 (uIcc y (y + u)) y (y + u) := by rw [hpoly]
        _ = iteratedDeriv 2 f ξ * u ^ 2 / 2 := by
          rw [heq]
          norm_num
    have hyabs : |y| ≤ M := le_trans (le_add_of_nonneg_right (abs_nonneg u)) hM
    have hyuabs : |y + u| ≤ M := (abs_add_le y u).trans hM
    have hξabs : |ξ| ≤ M := by
      have hylo := (abs_le.mp hyabs).1
      have hyhi := (abs_le.mp hyabs).2
      have hulo := (abs_le.mp hyuabs).1
      have huhi := (abs_le.mp hyuabs).2
      rcases hξ with ⟨hξlo, hξhi⟩
      rw [abs_le]
      constructor
      · have hlb : -M ≤ min y (y + u) := le_min hylo hulo
        exact le_trans hlb hξlo.le
      · have hub : max y (y + u) ≤ M := max_le hyhi huhi
        exact hξhi.le.trans hub
    have hM0 : 0 ≤ M := le_trans (by positivity : 0 ≤ |y| + |u|) hM
    have hcosh : Real.cosh ξ ≤ Real.cosh M := Real.cosh_le_cosh.mpr (by
      simpa [abs_of_nonneg hM0] using hξabs)
    have hsech : Paper.sech M ≤ Paper.sech ξ := by
      dsimp [Paper.sech]
      exact one_div_le_one_div_of_le (Real.cosh_pos ξ) hcosh
    have hcurv : Paper.sech M ^ 2 ≤ iteratedDeriv 2 f ξ := by
      have hs2 := pow_le_pow_left₀ (Paper.sech_pos M).le hsech 2
      rw [hsecond]
      have ht := Paper.tanh_sq_add_sech_sq ξ
      nlinarith
    have hcurv0 : 0 ≤ iteratedDeriv 2 f ξ :=
      le_trans (sq_nonneg (Paper.sech M)) hcurv
    constructor
    · rw [hrem]
      positivity
    · rw [hrem]
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      have hc : 0 < Real.cosh M := Real.cosh_pos M
      have hcurv' : 1 / Real.cosh M ^ 2 ≤ iteratedDeriv 2 f ξ := by
        simpa [Paper.sech, div_pow] using hcurv
      have hmul := mul_le_mul_of_nonneg_right hcurv' hu2
      field_simp [ne_of_gt hc] at hmul ⊢
      nlinarith [hmul]

private theorem scalarReferenceTerminalState_bound (β : ℝ) (hβ : 1 < β)
    (ω : Paper.BrownianSample) :
    |FRSB.optimalStateReal β (scalarReference β) ω 1| ≤
      |β| * |Paper.canonicalBrownian 1 ω| + β ^ 2 := by
  have hstate := FRSB.optimalState_integral_equation β (scalarReference β) ω
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have hM : ‖FRSB.M β (scalarReference β) 1 ω‖ ≤ 1 := by
    simpa only [FRSB.M, FRSB.jetProcess, FRSB.parisiSpatialJet_one] using
      Paper.norm_parisiGradient_le_one β (scalarReference β)
        (1, FRSB.optimalStateReal β (scalarReference β) ω 1)
  have hα0 : 0 ≤ FRSB.alpha (scalarReference β) 1 :=
    Paper.parisiCDF_nonneg (scalarReference β) 1
  have hα1 : FRSB.alpha (scalarReference β) 1 ≤ 1 :=
    Paper.parisiCDF_le_one (scalarReference β) 1
  have hdrift : ‖∫ s in (0 : ℝ)..1,
      β ^ 2 * FRSB.alpha (scalarReference β) s * FRSB.M β (scalarReference β) s ω‖ ≤ β ^ 2 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := β ^ 2)
      (f := fun s => β ^ 2 * FRSB.alpha (scalarReference β) s * FRSB.M β (scalarReference β) s ω)
      (fun s hs => by
        have hα0s : 0 ≤ FRSB.alpha (scalarReference β) s :=
          Paper.parisiCDF_nonneg (scalarReference β) s
        have hα1s : FRSB.alpha (scalarReference β) s ≤ 1 :=
          Paper.parisiCDF_le_one (scalarReference β) s
        have hm : ‖FRSB.M β (scalarReference β) s ω‖ ≤ 1 := by
          simpa only [FRSB.M, FRSB.jetProcess, FRSB.parisiSpatialJet_one] using
            Paper.norm_parisiGradient_le_one β (scalarReference β)
              (s, FRSB.optimalStateReal β (scalarReference β) ω s)
        change ‖β ^ 2 * FRSB.alpha (scalarReference β) s *
          FRSB.M β (scalarReference β) s ω‖ ≤ β ^ 2
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg β),
          Real.norm_of_nonneg hα0s]
        have hprod : FRSB.alpha (scalarReference β) s *
            ‖FRSB.M β (scalarReference β) s ω‖ ≤ 1 :=
          mul_le_one₀ hα1s (norm_nonneg _) hm
        nlinarith [mul_le_mul_of_nonneg_left hprod (sq_nonneg β)])
    simpa only [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), mul_one] using hh
  rw [hstate]
  have hstate' : Paper.canonicalBrownian (Real.toNNReal 1) ω =
      Paper.canonicalBrownian 1 ω := by norm_num
  rw [hstate']
  have hBrown' : |β * Paper.canonicalBrownian 1 ω| ≤ |β| * |Paper.canonicalBrownian 1 ω| := by
    rw [abs_mul]
  have hsum := abs_add_le (β * Paper.canonicalBrownian 1 ω)
    (∫ s in (0 : ℝ)..1, β ^ 2 * FRSB.alpha (scalarReference β) s *
      FRSB.M β (scalarReference β) s ω)
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
  calc
    |β * Paper.canonicalBrownian 1 ω +
        ∫ s in (0 : ℝ)..1, β ^ 2 * FRSB.alpha (scalarReference β) s *
          FRSB.M β (scalarReference β) s ω|
      ≤ |β * Paper.canonicalBrownian 1 ω| +
        |∫ s in (0 : ℝ)..1, β ^ 2 * FRSB.alpha (scalarReference β) s *
          FRSB.M β (scalarReference β) s ω| := hsum
    _ ≤ |β| * |Paper.canonicalBrownian 1 ω| + β ^ 2 := by
      exact add_le_add hBrown' (by simpa only [Real.norm_eq_abs] using hdrift)

private theorem scalarReferenceTerminalState_sq_integrable (β : ℝ) (hβ : 1 < β) :
    Integrable (fun ω : Paper.BrownianSample =>
      (FRSB.optimalStateReal β (scalarReference β) ω 1) ^ 2)
      Paper.canonicalBrownianMeasure := by
  have hBrownLaw : ProbabilityTheory.HasLaw (Paper.canonicalBrownian (1 : ℝ≥0))
      (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) Paper.canonicalBrownianMeasure :=
    Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval (1 : ℝ≥0)
  have hBrown : MemLp (fun ω : Paper.BrownianSample => Paper.canonicalBrownian 1 ω)
      2 Paper.canonicalBrownianMeasure := by
    exact hBrownLaw.hasGaussianLaw.memLp (by norm_num)
  have hBrownSq := hBrown.integrable_sq
  have hYmeas := FRSB.measurable_optimalStateReal_time β
    (ne_of_gt (lt_trans zero_lt_one hβ)) (scalarReference β)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have hmajor : Integrable (fun ω : Paper.BrownianSample =>
      2 * β ^ 2 * (Paper.canonicalBrownian 1 ω) ^ 2 + 2 * β ^ 4)
      Paper.canonicalBrownianMeasure := by
    exact (hBrownSq.const_mul (2 * β ^ 2)).add (integrable_const (2 * β ^ 4))
  apply hmajor.mono' (hYmeas.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    have hy := scalarReferenceTerminalState_bound β hβ ω
    have hbound : |FRSB.optimalStateReal β (scalarReference β) ω 1| ^ 2 ≤
        2 * β ^ 2 * (Paper.canonicalBrownian 1 ω) ^ 2 + 2 * β ^ 4 := by
      have hstate0 := abs_nonneg (FRSB.optimalStateReal β (scalarReference β) ω 1)
      have hbrown0 := abs_nonneg (Paper.canonicalBrownian 1 ω)
      have hsum0 : 0 ≤ |β| * |Paper.canonicalBrownian 1 ω| + β ^ 2 := by positivity
      have hsq := mul_le_mul hy hy hstate0 hsum0
      nlinarith [sq_nonneg (|β| * |Paper.canonicalBrownian 1 ω| - β ^ 2),
        sq_abs β, sq_abs (Paper.canonicalBrownian 1 ω)]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbound' := hbound
    rw [sq_abs] at hbound'
    exact hbound'

private theorem remainder_nonneg (y u : ℝ) : 0 ≤ scalarLogCoshRemainder y u :=
  (scalarLogCoshRemainder_lower y u (|y| + |u|) le_rfl).1

private theorem remainder_good_pointwise (β R y z : ℝ) (hβ2 : 0 ≤ β ^ 2)
    (hz : |z| ≤ 1) (hy : |y| ≤ R) :
    β ^ 4 / (2 * Real.cosh (R + β ^ 2) ^ 2) * z ^ 2 ≤
      scalarLogCoshRemainder y (β ^ 2 * z) := by
  have hu : |β ^ 2 * z| ≤ β ^ 2 := by
    rw [abs_mul, abs_of_nonneg hβ2]
    exact mul_le_of_le_one_right hβ2 hz
  have hM : |y| + |β ^ 2 * z| ≤ R + β ^ 2 := add_le_add hy hu
  have hloc := (scalarLogCoshRemainder_lower y (β ^ 2 * z) (R + β ^ 2) hM).2
  have heq : β ^ 4 / (2 * Real.cosh (R + β ^ 2) ^ 2) * z ^ 2 =
      (β ^ 2 * z) ^ 2 / (2 * Real.cosh (R + β ^ 2) ^ 2) := by
    ring
  rw [heq]
  exact hloc

private theorem primitive_energy_lower (β c : ℝ) (hβ0 : 0 < β) (hc : 0 < c)
    (hγ : ∀ p ∈ Icc (0 : ℝ) 1, c ≤ FRSB.GammaPrime β (scalarReference β) p)
    (μ : Paper.ParisiMeasure) :
    c * scalarReferencePrimitiveEnergy β μ ≤
      ∫ p in (0 : ℝ)..1,
        scalarReferencePrimitive β μ p ^ 2 * FRSB.GammaPrime β (scalarReference β) p := by
  have hdI : IntervalIntegrable
      (fun z => Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)
      volume 0 1 :=
    (Paper.parisiCDF_intervalIntegrable μ 0 1).sub
      (Paper.parisiCDF_intervalIntegrable (scalarReference β) 0 1)
  have hdOn : IntegrableOn
      (fun z => Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z)
      (uIcc (0 : ℝ) 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hdI
  have hprimCont : ContinuousOn (scalarReferencePrimitive β μ) (uIcc (0 : ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval_left hdOn
  have hP2 : ContinuousOn (fun p => scalarReferencePrimitive β μ p ^ 2) (uIcc (0 : ℝ) 1) :=
    hprimCont.pow 2
  have hbase : IntervalIntegrable (fun p => scalarReferencePrimitive β μ p ^ 2) volume 0 1 :=
    hP2.intervalIntegrable
  have hγcont : ContinuousOn (FRSB.GammaPrime β (scalarReference β)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact FRSB.continuousOn_GammaPrime β hβ0.ne' (scalarReference β)
  have hweight : IntervalIntegrable
      (fun p => scalarReferencePrimitive β μ p ^ 2 * FRSB.GammaPrime β (scalarReference β) p)
      volume 0 1 :=
    hbase.mul_continuousOn hγcont
  have hmono : ∫ p in (0 : ℝ)..1, c * scalarReferencePrimitive β μ p ^ 2 ≤
      ∫ p in (0 : ℝ)..1,
        scalarReferencePrimitive β μ p ^ 2 * FRSB.GammaPrime β (scalarReference β) p :=
    intervalIntegral.integral_mono_on zero_le_one (hbase.const_mul c) hweight (fun p hp => by
      have hcγ : c ≤ FRSB.GammaPrime β (scalarReference β) p := hγ p hp
      calc c * scalarReferencePrimitive β μ p ^ 2
          = scalarReferencePrimitive β μ p ^ 2 * c := mul_comm _ _
        _ ≤ scalarReferencePrimitive β μ p ^ 2 *
              FRSB.GammaPrime β (scalarReference β) p :=
          mul_le_mul_of_nonneg_left hcγ (sq_nonneg _))
  have hlin : ∫ p in (0 : ℝ)..1, c * scalarReferencePrimitive β μ p ^ 2 =
      c * scalarReferencePrimitiveEnergy β μ :=
    intervalIntegral.integral_const_mul c (fun p => scalarReferencePrimitive β μ p ^ 2)
  rw [hlin] at hmono
  exact hmono

private theorem energy_nonneg (β : ℝ) (μ : Paper.ParisiMeasure) :
    0 ≤ scalarReferencePrimitiveEnergy β μ := by
  unfold scalarReferencePrimitiveEnergy
  exact intervalIntegral.integral_nonneg zero_le_one (fun p _ => sq_nonneg _)

private theorem indicator_cs_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (W : Ω → ℝ) (T : Set Ω) (hT : MeasurableSet T)
    (hWnon : ∀ ω, 0 ≤ W ω) (hWmem : MemLp W 2 ν) :
    ∫ ω, T.indicator W ω ∂ν ≤
      Real.sqrt (∫ ω, W ω ^ 2 ∂ν) * Real.sqrt (ν.real T) := by
  obtain ⟨χ, hχ⟩ : ∃ χ : Ω → ℝ, χ = T.indicator (fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  have hχnon : ∀ ω, 0 ≤ χ ω := fun ω => by
    by_cases hω : ω ∈ T <;> simp [hχ, hω]
  have hχmem : MemLp χ 2 ν := by
    rw [hχ]
    apply MemLp.of_bound (measurable_const.indicator hT).aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases hω : ω ∈ T <;> simp [hω]
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff])
    (Filter.Eventually.of_forall hWnon) (Filter.Eventually.of_forall hχnon)
    (by simpa using hWmem) (by simpa using hχmem)
  have hχ2 : ∫ ω, χ ω ^ 2 ∂ν = ν.real T := by
    have h1 : (fun ω => χ ω ^ 2) = T.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases hω : ω ∈ T <;> simp [hχ, hω]
    rw [h1, integral_indicator_const (1 : ℝ) hT, smul_eq_mul, mul_one]
  have hWχ : ∫ ω, T.indicator W ω ∂ν = ∫ ω, W ω * χ ω ∂ν := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases hω : ω ∈ T <;> simp [hχ, hω]
  rw [hWχ]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hH
  rw [hχ2] at hH
  exact hH

private theorem tail_moment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (Z : Ω → ℝ) (T : Set Ω) (hT : MeasurableSet T)
    (hZsq : Integrable (fun ω => Z ω ^ 2) P) (hZb : ∀ ω, |Z ω| ≤ 1)
    (K : ℝ) (hK : ∫ ω, Z ω ^ 4 ∂P ≤ K) :
    ∫ ω, T.indicator (fun ω => Z ω ^ 2) ω ∂P ≤ Real.sqrt K * Real.sqrt (P.real T) := by
  have hmem : MemLp (fun ω => Z ω ^ 2) 2 P := by
    apply MemLp.of_bound hZsq.aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun ω => ?_
    show ‖Z ω ^ 2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h2 : |Z ω| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hZb ω)
    rwa [sq_abs] at h2
  have hK2 : ∫ ω, (Z ω ^ 2) ^ 2 ∂P = ∫ ω, Z ω ^ 4 ∂P := by
    congr 1
    funext ω
    ring
  have hcs : ∫ ω, T.indicator (fun ω => Z ω ^ 2) ω ∂P ≤
      Real.sqrt (∫ ω, (Z ω ^ 2) ^ 2 ∂P) * Real.sqrt (P.real T) :=
    indicator_cs_bound P (fun ω => Z ω ^ 2) T hT (fun ω => sq_nonneg _) hmem
  rw [hK2] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hK) (Real.sqrt_nonneg _))

private theorem chebyshev_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (Y : Ω → ℝ) (hY2 : Integrable (fun ω => Y ω ^ 2) P) (R : ℝ)
    (hR : 0 < R) (T : Set Ω) (hTmem : ∀ ω, ω ∈ T ↔ R < |Y ω|)
    (hTmeas : MeasurableSet T) :
    P.real T ≤ (∫ ω, Y ω ^ 2 ∂P) / R ^ 2 := by
  have hpoint : ∀ ω, T.indicator (fun _ => (1 : ℝ)) ω ≤ Y ω ^ 2 / R ^ 2 := by
    intro ω
    by_cases hω : ω ∈ T
    · have hy : R < |Y ω| := (hTmem ω).1 hω
      have hsq : R ^ 2 ≤ Y ω ^ 2 := by
        have h := pow_le_pow_left₀ hR.le hy.le 2
        rwa [sq_abs] at h
      have h1 : T.indicator (fun _ => (1 : ℝ)) ω = 1 := by simp [hω]
      rw [h1, le_div_iff₀ (pow_pos hR 2)]
      linarith
    · have h0 : T.indicator (fun _ => (1 : ℝ)) ω = 0 := by simp [hω]
      rw [h0]
      positivity
  have hi := integral_mono ((integrable_const (1 : ℝ)).indicator hTmeas)
    (hY2.div_const (R ^ 2)) hpoint
  rw [integral_indicator_const (1 : ℝ) hTmeas, smul_eq_mul, mul_one, integral_div] at hi
  exact hi

private theorem tail_numeric (β c R Q B pT : ℝ) (hβ : 0 ≤ β) (hQ : 0 ≤ Q) (hc : 0 < c)
    (hR : 0 < R) (hB : 0 ≤ B + 1) (hRbig : 6 * β ^ 2 * Real.sqrt (B + 1) ≤ c * R)
    (hpT : pT ≤ (B + 1) / R ^ 2) :
    Real.sqrt (6 * β ^ 4 * Q ^ 2) * Real.sqrt pT ≤ c / 2 * Q := by
  have hK : Real.sqrt (6 * β ^ 4 * Q ^ 2) ≤ 3 * β ^ 2 * Q := by
    have hsq : (3 * β ^ 2 * Q) ^ 2 = 9 * (β ^ 4 * Q ^ 2) := by ring
    have hx : 0 ≤ β ^ 4 * Q ^ 2 := by positivity
    calc Real.sqrt (6 * β ^ 4 * Q ^ 2) ≤ Real.sqrt ((3 * β ^ 2 * Q) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [hsq]; linarith)
      _ = 3 * β ^ 2 * Q := Real.sqrt_sq (mul_nonneg (by positivity) hQ)
  have hT : Real.sqrt pT ≤ Real.sqrt (B + 1) / R := by
    calc Real.sqrt pT ≤ Real.sqrt ((B + 1) / R ^ 2) := Real.sqrt_le_sqrt hpT
      _ = Real.sqrt (B + 1) / Real.sqrt (R ^ 2) := Real.sqrt_div hB (R ^ 2)
      _ = Real.sqrt (B + 1) / R := by rw [Real.sqrt_sq hR.le]
  have hkey : 3 * β ^ 2 * Real.sqrt (B + 1) / R ≤ c / 2 := by
    rw [div_le_iff₀ hR]
    linarith
  calc Real.sqrt (6 * β ^ 4 * Q ^ 2) * Real.sqrt pT
      ≤ (3 * β ^ 2 * Q) * (Real.sqrt (B + 1) / R) :=
        mul_le_mul hK hT (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hQ)
    _ = Q * (3 * β ^ 2 * Real.sqrt (B + 1) / R) := by ring
    _ ≤ Q * (c / 2) := mul_le_mul_of_nonneg_left hkey hQ
    _ = c / 2 * Q := by ring

private theorem scalar_core (β c R Q E : ℝ) (hβ0 : 0 < β) (hc : 0 < c) (hR : 0 < R)
    (hQ : 0 ≤ Q) (Y Z : Paper.BrownianSample → ℝ) (hYmeas : Measurable Y)
    (hY2 : Integrable (fun ω => Y ω ^ 2) Paper.canonicalBrownianMeasure)
    (hRbig : 6 * β ^ 2 * Real.sqrt ((∫ ω, Y ω ^ 2 ∂Paper.canonicalBrownianMeasure) + 1)
      ≤ c * R)
    (hZb : ∀ ω, |Z ω| ≤ 1)
    (hZsq : Integrable (fun ω => Z ω ^ 2) Paper.canonicalBrownianMeasure)
    (hfour : ∫ ω, Z ω ^ 4 ∂Paper.canonicalBrownianMeasure ≤ 6 * β ^ 4 * Q ^ 2)
    (hlow : c * Q ≤ ∫ ω, Z ω ^ 2 ∂Paper.canonicalBrownianMeasure)
    (hrem : Integrable (fun ω => scalarLogCoshRemainder (Y ω) (β ^ 2 * Z ω))
      Paper.canonicalBrownianMeasure)
    (hremU : ∫ ω, scalarLogCoshRemainder (Y ω) (β ^ 2 * Z ω)
      ∂Paper.canonicalBrownianMeasure ≤ E) :
    Q ≤ 4 * Real.cosh (R + β ^ 2) ^ 2 / (β ^ 4 * c) * E := by
  obtain ⟨T, hT⟩ : ∃ T : Set Paper.BrownianSample, T = {ω | R < |Y ω|} := ⟨_, rfl⟩
  have hTmem : ∀ ω, ω ∈ T ↔ R < |Y ω| := fun ω => by
    subst hT
    exact Iff.rfl
  have hTmeas : MeasurableSet T := by
    rw [hT]
    exact measurableSet_lt measurable_const hYmeas.abs
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
  have hB0 : 0 ≤ ∫ ω, Y ω ^ 2 ∂Paper.canonicalBrownianMeasure :=
    integral_nonneg fun ω => sq_nonneg _
  have hB1 : 0 ≤ (∫ ω, Y ω ^ 2 ∂Paper.canonicalBrownianMeasure) + 1 := by linarith
  have hpT : (Paper.canonicalBrownianMeasure).real T ≤
      ((∫ ω, Y ω ^ 2 ∂Paper.canonicalBrownianMeasure) + 1) / R ^ 2 := by
    have h1 := chebyshev_real Paper.canonicalBrownianMeasure Y hY2 R hR T hTmem hTmeas
    have h2 : (∫ ω, Y ω ^ 2 ∂Paper.canonicalBrownianMeasure) / R ^ 2 ≤
        ((∫ ω, Y ω ^ 2 ∂Paper.canonicalBrownianMeasure) + 1) / R ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans h2
  have htail : ∫ ω, T.indicator (fun ω => Z ω ^ 2) ω ∂Paper.canonicalBrownianMeasure ≤
      c / 2 * Q := by
    have h1 := tail_moment_le Paper.canonicalBrownianMeasure Z T hTmeas hZsq hZb
      (6 * β ^ 4 * Q ^ 2) hfour
    have h2 := tail_numeric β c R Q (∫ ω, Y ω ^ 2 ∂Paper.canonicalBrownianMeasure)
      ((Paper.canonicalBrownianMeasure).real T) hβ0.le hQ hc hR hB1 hRbig hpT
    exact h1.trans h2
  have hsplit : (∫ ω, Tᶜ.indicator (fun ω => Z ω ^ 2) ω ∂Paper.canonicalBrownianMeasure) +
      (∫ ω, T.indicator (fun ω => Z ω ^ 2) ω ∂Paper.canonicalBrownianMeasure) =
      ∫ ω, Z ω ^ 2 ∂Paper.canonicalBrownianMeasure := by
    rw [← integral_add (hZsq.indicator hTmeas.compl) (hZsq.indicator hTmeas)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases hω : ω ∈ T
    · simp [hω]
    · simp [hω]
  have hGood : c / 2 * Q ≤
      ∫ ω, Tᶜ.indicator (fun ω => Z ω ^ 2) ω ∂Paper.canonicalBrownianMeasure := by
    linarith
  have hpt : ∀ ω, β ^ 4 / (2 * Real.cosh (R + β ^ 2) ^ 2) *
      Tᶜ.indicator (fun ω => Z ω ^ 2) ω ≤ scalarLogCoshRemainder (Y ω) (β ^ 2 * Z ω) := by
    intro ω
    by_cases hω : ω ∈ T
    · have h0 : Tᶜ.indicator (fun ω => Z ω ^ 2) ω = 0 := by simp [hω]
      rw [h0, mul_zero]
      exact remainder_nonneg _ _
    · have hy : |Y ω| ≤ R := not_lt.mp (fun h => hω ((hTmem ω).2 h))
      have h1 : Tᶜ.indicator (fun ω => Z ω ^ 2) ω = Z ω ^ 2 := by simp [hω]
      rw [h1]
      exact remainder_good_pointwise β R (Y ω) (Z ω) hβ2 (hZb ω) hy
  have hWGint : Integrable (Tᶜ.indicator (fun ω => Z ω ^ 2))
      Paper.canonicalBrownianMeasure := hZsq.indicator hTmeas.compl
  have hI : ∫ ω, β ^ 4 / (2 * Real.cosh (R + β ^ 2) ^ 2) *
      Tᶜ.indicator (fun ω => Z ω ^ 2) ω ∂Paper.canonicalBrownianMeasure ≤
      ∫ ω, scalarLogCoshRemainder (Y ω) (β ^ 2 * Z ω) ∂Paper.canonicalBrownianMeasure :=
    integral_mono (hWGint.const_mul (β ^ 4 / (2 * Real.cosh (R + β ^ 2) ^ 2))) hrem hpt
  rw [integral_const_mul] at hI
  have hκ : 0 ≤ β ^ 4 / (2 * Real.cosh (R + β ^ 2) ^ 2) := by positivity
  have hA : β ^ 4 / (2 * Real.cosh (R + β ^ 2) ^ 2) * (c / 2 * Q) ≤ E :=
    (mul_le_mul_of_nonneg_left hGood hκ).trans (hI.trans hremU)
  have hβne : β ≠ 0 := hβ0.ne'
  have hcne : c ≠ 0 := hc.ne'
  have hcosh : Real.cosh (R + β ^ 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hCκ : 4 * Real.cosh (R + β ^ 2) ^ 2 / (β ^ 4 * c) *
      (β ^ 4 / (2 * Real.cosh (R + β ^ 2) ^ 2) * (c / 2)) = 1 := by
    field_simp
    norm_num
  have hC0 : 0 ≤ 4 * Real.cosh (R + β ^ 2) ^ 2 / (β ^ 4 * c) :=
    (div_pos (by positivity) (mul_pos (pow_pos hβ0 4) hc)).le
  calc Q = (4 * Real.cosh (R + β ^ 2) ^ 2 / (β ^ 4 * c) *
          (β ^ 4 / (2 * Real.cosh (R + β ^ 2) ^ 2) * (c / 2))) * Q := by
        rw [hCκ, one_mul]
    _ = 4 * Real.cosh (R + β ^ 2) ^ 2 / (β ^ 4 * c) *
          (β ^ 4 / (2 * Real.cosh (R + β ^ 2) ^ 2) * (c / 2 * Q)) := by ring
    _ ≤ 4 * Real.cosh (R + β ^ 2) ^ 2 / (β ^ 4 * c) * E :=
        mul_le_mul_of_nonneg_left hA hC0

end SKUpper

public theorem SKUpper.scalarReferenceComparisonPrimitiveCoercivity_of_deps :
    SKUpper.ScalarReferenceControlTaylorStatement →
      SKUpper.ScalarReferenceShiftIsometryStatement →
      SKUpper.ScalarReferenceShiftFourthMomentStatement →
      SKUpper.ScalarReferenceMultiplierLowerStatement →
      SKUpper.ScalarReferenceComparisonPrimitiveCoercivityStatement := by
  intro hTaylor hIsometry hFourth hMultiplier β hβ
  obtain ⟨c, hc, hγ⟩ := hMultiplier β hβ
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hYmeas : Measurable (fun ω : Paper.BrownianSample =>
      FRSB.optimalStateReal β (scalarReference β) ω 1) :=
    FRSB.measurable_optimalStateReal_time β hβ0.ne' (scalarReference β)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have hY2 : Integrable (fun ω : Paper.BrownianSample =>
      FRSB.optimalStateReal β (scalarReference β) ω 1 ^ 2) Paper.canonicalBrownianMeasure :=
    scalarReferenceTerminalState_sq_integrable β hβ
  have hB0 : 0 ≤ ∫ ω : Paper.BrownianSample,
      FRSB.optimalStateReal β (scalarReference β) ω 1 ^ 2 ∂Paper.canonicalBrownianMeasure :=
    integral_nonneg fun ω => sq_nonneg _
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 1 + 6 * β ^ 2 *
      Real.sqrt ((∫ ω : Paper.BrownianSample,
        FRSB.optimalStateReal β (scalarReference β) ω 1 ^ 2 ∂Paper.canonicalBrownianMeasure) + 1)
        / c := ⟨_, rfl⟩
  have hcne : c ≠ 0 := hc.ne'
  have hRpos : 0 < R := by
    have h0 : 0 ≤ 6 * β ^ 2 * Real.sqrt ((∫ ω : Paper.BrownianSample,
        FRSB.optimalStateReal β (scalarReference β) ω 1 ^ 2 ∂Paper.canonicalBrownianMeasure) + 1)
        / c := div_nonneg (by positivity) hc.le
    rw [hRdef]
    linarith
  have hRbig : 6 * β ^ 2 * Real.sqrt ((∫ ω : Paper.BrownianSample,
        FRSB.optimalStateReal β (scalarReference β) ω 1 ^ 2 ∂Paper.canonicalBrownianMeasure) + 1)
      ≤ c * R := by
    have hcd : c * (6 * β ^ 2 * Real.sqrt ((∫ ω : Paper.BrownianSample,
        FRSB.optimalStateReal β (scalarReference β) ω 1 ^ 2 ∂Paper.canonicalBrownianMeasure) + 1)
        / c) = 6 * β ^ 2 * Real.sqrt ((∫ ω : Paper.BrownianSample,
        FRSB.optimalStateReal β (scalarReference β) ω 1 ^ 2 ∂Paper.canonicalBrownianMeasure) + 1) := by
      field_simp
    rw [hRdef, mul_add, mul_one, hcd]
    linarith
  refine ⟨4 * Real.cosh (R + β ^ 2) ^ 2 / (β ^ 4 * c),
    (div_pos (by positivity) (mul_pos (pow_pos hβ0 4) hc)), fun μ => ?_⟩
  have hct := hTaylor β hβ μ
  have hshift : Integrable (fun ω => scalarReferenceControlShift β μ ω ^ 2)
        Paper.canonicalBrownianMeasure ∧
      ∫ ω, scalarReferenceControlShift β μ ω ^ 2 ∂Paper.canonicalBrownianMeasure =
        ∫ p in (0 : ℝ)..1,
          scalarReferencePrimitive β μ p ^ 2 * FRSB.GammaPrime β (scalarReference β) p :=
    hIsometry β hβ μ
  have hfour : ∫ ω, scalarReferenceControlShift β μ ω ^ 4 ∂Paper.canonicalBrownianMeasure ≤
      6 * β ^ 4 * scalarReferencePrimitiveEnergy β μ ^ 2 :=
    (hFourth β hβ μ).2
  have hlow : c * scalarReferencePrimitiveEnergy β μ ≤
      ∫ ω, scalarReferenceControlShift β μ ω ^ 2 ∂Paper.canonicalBrownianMeasure := by
    rw [hshift.2]
    exact primitive_energy_lower β c hβ0 hc hγ μ
  exact SKUpper.scalar_core β c R (scalarReferencePrimitiveEnergy β μ) (scalarExcess β μ)
    hβ0 hc hRpos (energy_nonneg β μ)
    (fun ω => FRSB.optimalStateReal β (scalarReference β) ω 1)
    (scalarReferenceControlShift β μ) hYmeas hY2 hRbig hct.2.1 hshift.1 hfour hlow hct.1
    hct.2.2
