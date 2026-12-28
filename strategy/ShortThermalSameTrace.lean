module
public import ShortThermalMatrixOrder
public import ShortThermalScalarBracket

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup Paper

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

theorem expectedFutureCovariance_integrableOn (q : Level) (z : Sample D) (i j : Fin D.N) :
    IntegrableOn (fun u => expectedFutureCovariance D q u z i j) (Ioi q) (freeMeasure D) := by
  rw [IntegrableOn, freeMeasure_restrict_above D q]
  apply (integrable_indicator_iff measurableSet_Ioi).mp
  let w : Field D.N := EuclideanSpace.single i 1+EuclideanSpace.single j 1
  let x : Field D.N := EuclideanSpace.single i 1
  let y : Field D.N := EuclideanSpace.single j 1
  let F (b : Field D.N) (u : Level) := if q < u then
    vectorMeasureExpectedFutureCovariance D.profile.val D.β (oldTime D) D.s q
      (oldTimeBound D) u b z.1 else 0
  have hF (b : Field D.N) : Integrable (F b) (D.profile.val : Measure Level) :=
    integrable_vectorMeasureExpectedFutureCovariance_tail D.profile.val D.β (oldTime D) D.s
      q (oldTimeBound D) b z.1
  refine (((hF w).sub (hF x)).sub (hF y)).div_const 2 |>.congr ?_
  filter_upwards with u
  by_cases hu : u ∈ Ioi q
  · simp only [Pi.sub_apply, F, ite_eq_left (show q < u from hu), indicator_of_mem hu,
      expectedFutureCovariance, vectorMeasureExpectedFutureCovarianceMatrix, w, x, y]
  · simp only [Pi.sub_apply, F, ite_eq_right (show ¬ q < u from hu), indicator_of_notMem hu,
      sub_self, zero_div]

theorem hessian_covarianceDifference (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    ∀ᵐ z ∂physicalLaw D, ∀ i j : Fin D.N,
      spinHessian D q z.1 i j = spinCovariance D q z.1 i j -
        ∫ u in Ioi q, spinCovariance D q z.1 i j - expectedFutureCovariance D q u z i j
          ∂freeMeasure D := by
  let : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  filter_upwards [hessian_future_covariance D hN ht q] with z hz
  intro i j
  have h := hz i j
  change spinHessian D q z.1 i j = _ at h
  rw [integral_sub (integrable_const _) (expectedFutureCovariance_integrableOn D q z i j),
    setIntegral_const, smul_eq_mul, freeMeasure_tailMass D q, h]
  unfold cdf
  ring

def scalarTraceCoefficient (β : ℝ) (μ : Paper.ParisiMeasure) (p : Level) : ℝ :=
  ∫ ω, (scalarPathMagnetization β μ p ω)^2 *
    (1-(scalarPathMagnetization β μ p ω)^2) ∂canonicalBrownianMeasure

def scalarBranchTraceCoefficient (β : ℝ) (μ : Paper.ParisiMeasure) (p u : Level) : ℝ :=
  ∫ ω, (scalarPathMagnetization β μ p ω)^2 *
    (scalarFutureVariance β μ p u (scalarField β μ p ω)-(scalarPathMagnetization β μ p ω)^2)
      ∂canonicalBrownianMeasure

theorem scalarTraceCoefficient_integrable (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (p : Level) : Integrable (fun ω => (scalarPathMagnetization β μ p ω)^2 *
      (1-(scalarPathMagnetization β μ p ω)^2)) canonicalBrownianMeasure := by
  let m := scalarPathMagnetization β μ p
  have hm : Measurable m := (scalarPathMagnetization_adapted β hβ μ p).mono
    (canonicalBrownianFiltration.le _) le_rfl
  apply Integrable.of_bound ((hm.pow_const 2).mul (measurable_const.sub (hm.pow_const 2))).aestronglyMeasurable 1
  filter_upwards with ω
  have hb : m ω^2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (magField_bound β μ p _) 2).trans_eq (one_pow _)
  change ‖m ω^2*(1-m ω^2)‖ ≤ 1
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hb))]
  exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith only [sq_nonneg (m ω)])).trans hb

theorem scalarTraceCoefficient_bounds (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (p : Level) : scalarTraceCoefficient β μ p ∈ Icc 0 (scalarFieldSquareConstant β*(p:ℝ)) := by
  let m := scalarPathMagnetization β μ p
  have hpos (ω : BrownianSample) : 0 ≤ m ω^2*(1-m ω^2) := by
    have hb : m ω^2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (magField_bound β μ p _) 2).trans_eq (one_pow _)
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hb)
  have hn := scalarField_secondMoment β hβ μ p
  refine ⟨integral_nonneg hpos, (integral_mono_of_nonneg (.of_forall hpos) hn.1 ?_).trans hn.2⟩
  filter_upwards with ω
  refine (mul_le_of_le_one_right (sq_nonneg _) (by linarith only [sq_nonneg (m ω)])).trans ?_
  rw [← sq_abs (m ω), ← sq_abs (scalarField β μ p ω)]
  exact pow_le_pow_left₀ (abs_nonneg _) (magField_le_abs β hβ μ p _) 2

theorem scalarBranchTraceCoefficient_bounds (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {p u : Level} (hpu : p ≤ u) :
    scalarBranchTraceCoefficient β μ p u ∈ Icc 0 (scalarTraceCoefficient β μ p) := by
  let m := scalarPathMagnetization β μ p
  let F := fun ω => scalarFutureVariance β μ p u (scalarField β μ p ω)
  have h0 (ω : BrownianSample) : 0 ≤ m ω^2*(F ω-m ω^2) :=
    mul_nonneg (sq_nonneg _) (scalarFutureVariance_bracket β hβ μ hpu (scalarField β μ p ω)).1
  have h1 (ω : BrownianSample) : m ω^2*(F ω-m ω^2) ≤ m ω^2*(1-m ω^2) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right
      (scalarFutureVariance_between β μ hpu (scalarField β μ p ω)).2 _) (sq_nonneg _)
  refine ⟨integral_nonneg h0, integral_mono_of_nonneg (.of_forall h0)
    (scalarTraceCoefficient_integrable β hβ μ p) (.of_forall h1)⟩

def sameLevelTrace (β : ℝ) (p : Level) : ℝ :=
  scalarTraceCoefficient β (imageProfile D) (varianceMap D p) * meanHessianCovariance D p -
    ∫ u in Ioi p, scalarBranchTraceCoefficient β (imageProfile D) (varianceMap D p) (varianceMap D u) *
      branchHessianCovariance D p u ∂freeMeasure D

theorem sameLevelTrace_bounds (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hφ : Monotone (varianceMap D)) (β : ℝ) (hβ : β ≠ 0) (p : Level) :
    sameLevelTrace D β p ∈ Icc 0
      (scalarFieldSquareConstant β*(varianceMap D p:ℝ)*meanHessianCovariance D p) := by
  let μ := imageProfile D
  let q := varianceMap D p
  let f := fun u => scalarBranchTraceCoefficient β μ q (varianceMap D u) * branchHessianCovariance D p u
  let C := scalarTraceCoefficient β μ q * meanHessianCovariance D p
  have hS := scalarTraceCoefficient_bounds β hβ μ q
  have hH := (traceChain D hN ht p).1
  have h0 : 0 ≤ C := mul_nonneg hS.1 hH
  have hb (u : Level) (hu : u ∈ Ioi p) : f u ∈ Icc 0 C := by
    have hl := scalarBranchTraceCoefficient_bounds β hβ μ (hφ hu.le)
    have hr := branchHessianCovariance_le D hN ht hu.le
    exact ⟨mul_nonneg hl.1 hr.1, mul_le_mul hl.2 hr.2 hr.1 hS.1⟩
  let : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hn : 0 ≤ ∫ u in Ioi p, f u ∂freeMeasure D :=
    setIntegral_nonneg measurableSet_Ioi (fun u hu => (hb u hu).1)
  have hle : (∫ u in Ioi p, f u ∂freeMeasure D) ≤ C := by
    calc
      _ ≤ ∫ _ in Ioi p, C ∂freeMeasure D := setIntegral_mono_of_nonneg
        (fun u hu => (hb u hu).1) (fun u hu => (hb u hu).2) (integrable_const _)
      _ = (1-cdf D p)*C := by rw [setIntegral_const, smul_eq_mul, freeMeasure_tailMass D p]
      _ ≤ C := mul_le_of_le_one_left h0 (by linarith only [(cdf_positive D p).le])
  exact ⟨sub_nonneg.mpr hle, (sub_le_self _ hn).trans (mul_le_mul_of_nonneg_right hS.2 hH)⟩

end
end SKSharp.Thermal
