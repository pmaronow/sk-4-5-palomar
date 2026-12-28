module
public import EnergyCovariance
public import EnergyTrace

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def covarianceOperator (D : Trial) (q : Level) (ω : Path.Point D) : Field D.N →L[ℝ] Field D.N :=
  (Matrix.toEuclideanCLM (n:=Fin D.N) (𝕜:=ℝ)) (covarianceMatrix D q ω)

theorem covarianceForm_eq_inner (D : Trial) (q : Level) (v : Field D.N) (ω : Path.Point D) :
    Path.covarianceForm D q v ω = ⟪v, covarianceOperator D q ω v⟫_ℝ := by
  simp only [Path.covarianceForm,covarianceOperator,covarianceMatrix,PiLp.inner_apply,
    RCLike.inner_apply,conj_trivial,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,
    Matrix.smul_apply,smul_eq_mul]
  rw [div_eq_inv_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem covarianceOperator_sq_norm_le (D : Trial) (q : Level) (ω : Path.Point D) :
    ‖covarianceOperator D q ω‖^2 ≤ V D q ω := by
  let C := covarianceMatrix D q ω
  let L := covarianceOperator D q ω
  have hV := V_nonneg D q ω
  have hLe : ‖L‖ ≤ Real.sqrt (V D q ω) := by
    refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
    have hSq : ‖L v‖^2 ≤ V D q ω*‖v‖^2 := by
      rw [V_eq_sum,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [L,covarianceOperator,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,
        Real.norm_eq_abs,sq_abs]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C i) (fun j => v j)
    have hP := Real.sq_sqrt hV
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hP]
    exact hSq
  exact (pow_le_pow_left₀ (norm_nonneg _) hLe 2).trans_eq (Real.sq_sqrt hV)

theorem covarianceOperator_norm_mul_le (D : Trial) (q u : Level) (ω : Path.Point D) :
    ‖covarianceOperator D q ω‖*‖covarianceOperator D u ω‖ ≤ (V D q ω+V D u ω)/2 := by
  nlinarith only [covarianceOperator_sq_norm_le D q ω,covarianceOperator_sq_norm_le D u ω,
    sq_nonneg (‖covarianceOperator D q ω‖-‖covarianceOperator D u ω‖)]

theorem V_mul_cdf_sq_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) :
    ∀ᵐ ω ∂Path.law D, ∀ q : Level,
      cdf D q ^ 2 * V D q ω ≤ traceRate D q ω / clockMass D.N D.β D.ρ := by
  have hOrders : ∀ᵐ ω ∂Path.law D, ∀ q : Level,
      (spinCovariance D q ω.1).PosSemidef ∧
      (spinHessian D q ω.1 - cdf D q • spinCovariance D q ω.1).PosSemidef ∧
      (spinCovariance D q ω.1 - spinHessian D q ω.1).PosSemidef ∧
      fieldSpeed D.β D.ρ/(D.N:ℝ) * (spinHessian D q ω.1 * spinHessian D q ω.1).trace ≤
        clockMass D.N D.β D.ρ := (native.spin.2.1 D hN hρ).2.2.2
  have hSize : (0:ℝ) < D.N := Nat.cast_pos.mpr D.positiveSize
  filter_upwards [hOrders] with ω hω q
  let C := spinCovariance D q ω.1
  let H := spinHessian D q ω.1
  let c := cdf D q
  obtain ⟨hC,hA,_,_⟩ := hω q
  have hc : 0 ≤ c := Paper.parisiCDF_nonneg _ _
  have hH : H.PosSemidef := by
    have h := hA.add (hC.smul hc)
    exact (sub_add_cancel H (c • C)) ▸ h
  have hCH := matrix_trace_mul_nonneg (H-c • C) C hA hC
  have hHH := matrix_trace_mul_nonneg H (H-c • C) hH hA
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at hCH
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at hHH
  have h : c^2*(C*C).trace ≤ (H*H).trace := by nlinarith only [hHH,mul_nonneg hc hCH]
  have hSc : fieldSpeed D.β D.ρ/(D.N:ℝ) * (H*H).trace / clockMass D.N D.β D.ρ =
      (H*H).trace/(D.N:ℝ)^2 := by
    simp only [clockMass,fieldSpeed]
    field_simp [D.positiveBeta.ne',hρ.ne',hSize.ne']
  rw [V_eq,traceRate,hSc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

end
end SKSharp.Energy
