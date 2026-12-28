module
public import EnergyBranchArm
public import EnergyMatrixCauchy
public import ShortThermalMatrixOrder

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 730000
set_option backward.isDefEq.respectTransparency false

def covarianceDifference (D : Trial) (p u : Level) (ω : Path.Point D) : RealMatrix D.N :=
  (D.N:ℝ)⁻¹ • (spinCovariance D p ω.1 - Matrix.of (Thermal.expectedFutureCovariance D p u ω))

theorem covarianceMatrix_ae_posSemidef (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) :
    ∀ᵐ ω ∂Path.law D, ∀ p, (covarianceMatrix D p ω).PosSemidef := by
  have h : ∀ᵐ ω : Sample D ∂physicalLaw D, ∀ p,
      (spinCovariance D p ω.1).PosSemidef := ((native.spin.2.1 D hN hρ).2.2.2).mono fun _ h p => (h p).1
  show ∀ᵐ ω : Sample D ∂physicalLaw D, ∀ p, (covarianceMatrix D p ω).PosSemidef
  exact h.mono fun ω hw p => (hw p).smul (by positivity)

theorem covarianceDifference_order (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p u : Level} (hpu : p ≤ u) : ∀ᵐ ω ∂Path.law D,
      (covarianceDifference D p u ω).PosSemidef ∧
      (covarianceMatrix D p ω - covarianceDifference D p u ω).PosSemidef := by
  show ∀ᵐ ω : Sample D ∂physicalLaw D, _
  filter_upwards [Thermal.futureCovariance_matrix_order D hN hρ hpu] with ω hω
  refine ⟨hω.2.smul (by positivity),?_⟩
  simp only [covarianceMatrix,covarianceDifference,smul_sub,sub_sub_cancel]
  exact hω.1.smul (by positivity)

theorem sideArm_contraction (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t r p : Level} (htr : t ≤ r) {H : MomentBranch D → ℝ} (hH : Measurable H)
    {L : ℝ} (hL : ∀ z, ‖H z‖ ≤ L)
    (A : Path.Point D → RealMatrix D.N) (W : Path.Point D → ℝ)
    (hA : ∀ᵐ ω ∂Path.law D, (A ω).PosSemidef ∧ (covarianceMatrix D p ω - A ω).PosSemidef) :
    ∀ᵐ ω ∂Path.law D,
      |W ω * ⟪Path.x D p ω,matrixOp (A ω) (branchExterior D t r H ω)⟫_ℝ| ≤
      Real.sqrt (Path.covarianceForm D p (Path.x D p ω) ω) *
      Real.sqrt (((V D t ω+V D p ω)/2)*W ω^2 *
        ∫ z, (H z)^2 ∂momentBranchKernel D t r (show Sample D from ω)) := by
  filter_upwards [hA,branchExterior_sq_norm_le D hN hρ htr hH hL] with ω ha hb
  let b := branchExterior D t r H ω
  let J := Path.covarianceForm D p (Path.x D p ω) ω
  let S := ∫ z, (H z)^2 ∂momentBranchKernel D t r (show Sample D from ω)
  let K := (V D t ω+V D p ω)/2
  have hS : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have hc : ⟪b,covarianceOperator D p ω b⟫_ℝ ≤ K*S := by
    calc
      _ ≤ ‖covarianceOperator D p ω‖*‖b‖^2 := inner_op_le_norm _ _
      _ ≤ ‖covarianceOperator D p ω‖*(‖covarianceOperator D t ω‖*S) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = (‖covarianceOperator D t ω‖*‖covarianceOperator D p ω‖)*S := by ring
      _ ≤ K*S := mul_le_mul_of_nonneg_right (covarianceOperator_norm_mul_le D t p ω) hS
  have h₀ := matrixInner_abs_le_of_order ha.1 ha.2 (Path.x D p ω) b
  have h₁ : ⟪Path.x D p ω,matrixOp (covarianceMatrix D p ω) (Path.x D p ω)⟫_ℝ = J :=
    (covarianceForm_eq_inner D p (Path.x D p ω) ω).symm
  rw [h₁] at h₀
  calc
    _ = |W ω| * |⟪Path.x D p ω,matrixOp (A ω) b⟫_ℝ| := abs_mul _ _
    _ ≤ |W ω| * (Real.sqrt J*Real.sqrt (K*S)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact h₀.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (Real.sqrt_nonneg _))
    _ = Real.sqrt J*Real.sqrt (K*W ω^2*S) := by
      rw [show K*W ω^2*S = (W ω)^2*(K*S) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
      ring

end
end SKSharp.Energy
