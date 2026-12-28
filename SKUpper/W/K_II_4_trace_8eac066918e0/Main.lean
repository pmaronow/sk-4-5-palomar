module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.II.SupportTraceParts

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

private theorem trace_chain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H C : Matrix ι ι ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hH : H.PosSemidef) (hC : C.PosSemidef) (hHC : (H - c • C).PosSemidef) :
    0 ≤ Matrix.trace (H * C) ∧ 0 ≤ Matrix.trace (C * C) ∧
      c * Matrix.trace (H * C) ≤ Matrix.trace (H * H) ∧
      c ^ 2 * Matrix.trace (C * C) ≤ Matrix.trace (H * H) := by
  have h1 := QuantitativePaper.matrix_trace_mul_nonneg H (H - c • C) hH hHC
  have h2 := QuantitativePaper.matrix_trace_mul_nonneg (H - c • C) C hHC hC
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at h1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at h2
  refine ⟨QuantitativePaper.matrix_trace_mul_nonneg H C hH hC,
    QuantitativePaper.matrix_trace_mul_nonneg C C hC hC, ?_, ?_⟩
  · linarith
  · nlinarith [mul_nonneg hc h2]

public theorem W.K_II_4_trace_8eac066918e0.main :
    SpinMomentsBracketsMatrixOrderStatement → SupportTraceMatrixStatement := by
  unfold SupportTraceMatrixStatement
  intro _ hmatrix D hT q _ hmean
  unfold SpinMomentsBracketsMatrixOrderStatement at hmatrix
  unfold MomentTrial at hT
  obtain ⟨hN, _, hρ, _⟩ := hT
  obtain ⟨_, _, _, horders⟩ := hmatrix D hN hρ
  have hs : 0 < D.s := D.floorRange.1
  have hm : 0 < cdf D q :=
    lt_of_lt_of_le hs (QuantitativePaper.scalarFloor_cdf_lower D.profile.property q.property.1)

  have hpt : ∀ᵐ z ∂physicalLaw D,
      0 ≤ Matrix.trace (spinHessian D q z.1 * spinCovariance D q z.1) ∧
      0 ≤ Matrix.trace (spinCovariance D q z.1 * spinCovariance D q z.1) ∧
      cdf D q * Matrix.trace (spinHessian D q z.1 * spinCovariance D q z.1) ≤
        Matrix.trace (spinHessian D q z.1 * spinHessian D q z.1) ∧
      cdf D q ^ 2 * Matrix.trace (spinCovariance D q z.1 * spinCovariance D q z.1) ≤
        Matrix.trace (spinHessian D q z.1 * spinHessian D q z.1) := by
    filter_upwards [horders] with z hz
    obtain ⟨hC, hHC, _, _⟩ := hz q
    have hH : (spinHessian D q z.1).PosSemidef := by
      have hsum := hHC.add (hC.smul hm.le)
      rwa [sub_add_cancel] at hsum
    exact trace_chain _ _ _ hm.le hH hC hHC

  have htle : oldTime D ≤ 1 := oldTimeBound D
  have hIHHtilt : Integrable (fun x : QuantitativePaper.VectorDisorderBrownianSample D.N =>
      Matrix.trace (QuantitativePaper.vectorMeasureHessianMatrix D.profile.val D.β
        (oldTime D) htle q x * QuantitativePaper.vectorMeasureHessianMatrix D.profile.val D.β
        (oldTime D) htle q x))
      (QuantitativePaper.vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) := by
    simp_rw [QuantitativePaper.vectorMeasureHessianMatrix_trace_square]
    exact QuantitativePaper.integrable_vectorMeasureHessianEnergy
      D.profile.val D.β (oldTime D) D.s htle q
  have hmap := QuantitativePaper.measurePreserving_vectorMeasureSpinPathLaw_fst
    (n := D.N) D.profile.val D.β (oldTime D) D.s htle
  have hIHH : Integrable (fun z : Sample D =>
      Matrix.trace (spinHessian D q z.1 * spinHessian D q z.1)) (physicalLaw D) :=
    hmap.integrable_comp_of_integrable hIHHtilt
  have hIHHc : Integrable (fun z : Sample D =>
      Matrix.trace (spinHessian D q z.1 * spinHessian D q z.1) / cdf D q) (physicalLaw D) :=
    hIHH.div_const _
  have hIHHc2 : Integrable (fun z : Sample D =>
      Matrix.trace (spinHessian D q z.1 * spinHessian D q z.1) / cdf D q ^ 2)
      (physicalLaw D) :=
    hIHH.div_const _

  have hIntHC : (∫ z, Matrix.trace (spinHessian D q z.1 * spinCovariance D q z.1)
      ∂physicalLaw D) ≤
      (∫ z, Matrix.trace (spinHessian D q z.1 * spinHessian D q z.1) ∂physicalLaw D) /
        cdf D q := by
    rw [← integral_div]
    apply integral_mono_of_nonneg (hpt.mono fun z hz => hz.1) hIHHc
    filter_upwards [hpt] with z hz
    exact (le_div_iff₀ hm).2 (by linarith [hz.2.2.1])
  have hIntCC : (∫ z, Matrix.trace (spinCovariance D q z.1 * spinCovariance D q z.1)
      ∂physicalLaw D) ≤
      (∫ z, Matrix.trace (spinHessian D q z.1 * spinHessian D q z.1) ∂physicalLaw D) /
        cdf D q ^ 2 := by
    rw [← integral_div]
    apply integral_mono_of_nonneg (hpt.mono fun z hz => hz.2.1) hIHHc2
    filter_upwards [hpt] with z hz
    exact (le_div_iff₀ (pow_pos hm 2)).2 (by linarith [hz.2.2.2])
  have hNsq : (0 : ℝ) ≤ (D.N : ℝ) ^ 2 := sq_nonneg _
  have hmean' : (∫ z, Matrix.trace (spinHessian D q z.1 * spinHessian D q z.1)
      ∂physicalLaw D) / (D.N : ℝ) ^ 2 ≤ 4 / clockMass D.N D.β D.ρ := hmean
  constructor
  · unfold meanHessianCovariance
    calc (∫ z, Matrix.trace (spinHessian D q z.1 * spinCovariance D q z.1) ∂physicalLaw D) /
          (D.N : ℝ) ^ 2
        ≤ ((∫ z, Matrix.trace (spinHessian D q z.1 * spinHessian D q z.1) ∂physicalLaw D) /
            cdf D q) / (D.N : ℝ) ^ 2 := div_le_div_of_nonneg_right hIntHC hNsq
      _ = ((∫ z, Matrix.trace (spinHessian D q z.1 * spinHessian D q z.1) ∂physicalLaw D) /
            (D.N : ℝ) ^ 2) / cdf D q := by ring
      _ ≤ (4 / clockMass D.N D.β D.ρ) / cdf D q := div_le_div_of_nonneg_right hmean' hm.le
      _ = 4 / (clockMass D.N D.β D.ρ * cdf D q) := div_div _ _ _
  · unfold meanCovarianceSquare
    calc (∫ z, Matrix.trace (spinCovariance D q z.1 * spinCovariance D q z.1) ∂physicalLaw D) /
          (D.N : ℝ) ^ 2
        ≤ ((∫ z, Matrix.trace (spinHessian D q z.1 * spinHessian D q z.1) ∂physicalLaw D) /
            cdf D q ^ 2) / (D.N : ℝ) ^ 2 := div_le_div_of_nonneg_right hIntCC hNsq
      _ = ((∫ z, Matrix.trace (spinHessian D q z.1 * spinHessian D q z.1) ∂physicalLaw D) /
            (D.N : ℝ) ^ 2) / cdf D q ^ 2 := by ring
      _ ≤ (4 / clockMass D.N D.β D.ρ) / cdf D q ^ 2 :=
          div_le_div_of_nonneg_right hmean' (sq_nonneg _)
      _ = 4 / (clockMass D.N D.β D.ρ * cdf D q ^ 2) := div_div _ _ _

end SKUpper
end
