module
public import EnergyCovarianceOperator
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

abbrev matrixOp {n : ℕ} (A : RealMatrix n) : Field n →L[ℝ] Field n :=
  (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ)) A

theorem matrixInner_nonneg {n : ℕ} {A : RealMatrix n} (hA : A.PosSemidef) (v : Field n) :
    0 ≤ ⟪v,matrixOp A v⟫_ℝ := by
  have h := hA.dotProduct_mulVec_nonneg (fun i => v i)
  simpa only [matrixOp,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,
    Matrix.ofLp_toEuclideanCLM,dotProduct,Pi.star_apply,star_trivial,mul_comm] using h

theorem matrixInner_symm {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian) (v w : Field n) :
    ⟪v,matrixOp A w⟫_ℝ = ⟪w,matrixOp A v⟫_ℝ := by
  simp only [matrixOp,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,
    Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : A j i = A i j := by
    simpa only [Matrix.conjTranspose_apply,star_trivial] using congrFun (congrFun hA.eq i) j
  rw [e]
  ring

theorem matrixInner_mono {n : ℕ} {A C : RealMatrix n} (hAC : (C-A).PosSemidef) (v : Field n) :
    ⟪v,matrixOp A v⟫_ℝ ≤ ⟪v,matrixOp C v⟫_ℝ := by
  have h := matrixInner_nonneg hAC v
  simp only [matrixOp,map_sub,sub_apply,inner_sub_right] at h
  exact sub_nonneg.mp h

theorem matrixInner_abs_le {n : ℕ} {A : RealMatrix n} (hA : A.PosSemidef) (v w : Field n) :
    |⟪v,matrixOp A w⟫_ℝ| ≤ Real.sqrt ⟪v,matrixOp A v⟫_ℝ * Real.sqrt ⟪w,matrixOp A w⟫_ℝ := by
  have hq (t : ℝ) : 0 ≤ ⟪v,matrixOp A v⟫_ℝ * (t*t) + 2*⟪v,matrixOp A w⟫_ℝ * t + ⟪w,matrixOp A w⟫_ℝ := by
    have h := matrixInner_nonneg hA (t • v+w)
    simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right] at h
    rw [matrixInner_symm hA.isHermitian w v] at h
    nlinarith only [h]
  have hD := discrim_le_zero hq
  unfold discrim at hD
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (matrixInner_nonneg hA v),Real.sq_sqrt (matrixInner_nonneg hA w)]
  nlinarith only [hD]

theorem matrixInner_abs_le_of_order {n : ℕ} {A C : RealMatrix n}
    (hA : A.PosSemidef) (hAC : (C-A).PosSemidef) (v w : Field n) :
    |⟪v,matrixOp A w⟫_ℝ| ≤ Real.sqrt ⟪v,matrixOp C v⟫_ℝ * Real.sqrt ⟪w,matrixOp C w⟫_ℝ :=
  (matrixInner_abs_le hA v w).trans (mul_le_mul
    (Real.sqrt_le_sqrt (matrixInner_mono hAC v)) (Real.sqrt_le_sqrt (matrixInner_mono hAC w))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem inner_op_le_norm {n : ℕ} (L : Field n →L[ℝ] Field n) (v : Field n) :
    ⟪v,L v⟫_ℝ ≤ ‖L‖*‖v‖^2 := by
  calc
    _ ≤ |⟪v,L v⟫_ℝ| := le_abs_self _
    _ ≤ ‖v‖*‖L v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖*(‖L‖*‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

end
end SKSharp.Energy
