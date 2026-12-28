module
public import SKUpper.Statements.IV.ActualCurvatureParts

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SKUpper

theorem actualCurvatureActualSpeedJets : ActualCurvatureActualSpeedJetsStatement := by
  intro β hβ d hd μ
  have hdpos : 0 < d := lt_of_lt_of_le (by positivity) hd.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Paper.parisiPotential_terminal, Real.log_mul (by norm_num) (Real.cosh_pos x).ne']
    ring
  · intro j p hp x
    exact FRSB.parisiSpatialJet_eq_iteratedDeriv _ _ _ _ _ hp
  · intro ω p hp
    simpa only [Real.sq_sqrt hdpos.le, FRSB.alpha] using
      FRSB.optimalState_integral_equation (Real.sqrt d) μ ω hp
  · simp only [HexagonPaper.scalarVarianceGamma, FRSB.Gamma,
      HexagonPaper.scalar_variance_magnetization_initial d hdpos μ, zero_pow (by decide : 2 ≠ 0),
      integral_zero]
  · intro p hp
    exact ⟨mul_nonneg hdpos.le (integral_nonneg fun _ => sq_nonneg _),
      HexagonPaper.scalar_variance_Gamma_hasDerivWithinAt d hdpos μ p hp⟩

theorem actualCurvatureCurvatureInterval : ActualCurvatureCurvatureIntervalStatement := by
  intro β hβ d hd μ
  have hdpos : 0 < d := lt_of_lt_of_le (by positivity) hd.1
  have hθ : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
  have hA : ContinuousOn (actualScalarCurvatureA d μ) (Icc (0 : ℝ) 1) :=
    FRSB.continuousOn_integral_jetProcess_pow (Real.sqrt d) hθ μ 2 2
  have hB : ContinuousOn (actualScalarCurvatureB d μ) (Icc (0 : ℝ) 1) :=
    FRSB.continuousOn_integral_jetProcess_pow (Real.sqrt d) hθ μ 1 3
  refine ⟨fun p hp => ⟨FRSB.integrable_jetProcess_pow _ hθ _ 2 2 hp,
    FRSB.integrable_jetProcess_pow _ hθ μ 1 3 hp⟩, ?_⟩
  intro x y hxy
  have hxy' : (x : ℝ) ≤ y := hxy
  have hsub : Icc (x : ℝ) (y : ℝ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc x.property.1 y.property.2
  refine ⟨?_, ?_⟩
  · exact ((hA.mono hsub).intervalIntegrable_of_Icc hxy').sub
      (((Paper.parisiCDF_intervalIntegrable μ x y).const_mul 2).mul_continuousOn
        ((hB.mono hsub).mono (uIcc_of_le hxy').subset))
  · rw [HexagonPaper.scalarVarianceK_eq_GammaPrime d hdpos μ,
      HexagonPaper.scalarVarianceK_eq_GammaPrime d hdpos μ,
      FRSB.GammaPrime_interval_integral _ hθ μ x.property y.property hxy']
    have hpow : (Real.sqrt d) ^ 4 = d ^ 2 := by
      calc
        (Real.sqrt d) ^ 4 = ((Real.sqrt d) ^ 2) ^ 2 := by ring
        _ = d ^ 2 := by rw [Real.sq_sqrt hdpos.le]
    rw [hpow]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le hxy'
    intro p hp
    unfold actualScalarCurvatureSource actualScalarCurvatureA actualScalarCurvatureB
    have hp' := hsub (Ioo_subset_Icc_self hp)
    change (∫ ω, FRSB.D (Real.sqrt d) μ p ω ^ 2 -
      2 * Paper.parisiCDF μ p * FRSB.C (Real.sqrt d) μ p ω ^ 3 ∂Paper.canonicalBrownianMeasure) = _
    rw [integral_sub (FRSB.integrable_jetProcess_pow _ hθ μ 2 2 hp')
      ((FRSB.integrable_jetProcess_pow _ hθ μ 1 3 hp').const_mul (2 * Paper.parisiCDF μ p)),
      integral_const_mul]

end SKUpper
