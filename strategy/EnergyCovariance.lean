module
public import LowerConditionalSquare
public import EnergyMatrixRoot

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def covarianceMatrix (D : Trial) (q : Level) (ω : Path.Point D) : RealMatrix D.N :=
  (D.N:ℝ)⁻¹ • spinCovariance D q ω.1

def V (D : Trial) (q : Level) (ω : Path.Point D) : ℝ :=
  (covarianceMatrix D q ω * covarianceMatrix D q ω).trace

theorem V_eq (D : Trial) (q : Level) (ω : Path.Point D) :
    V D q ω = (spinCovariance D q ω.1 * spinCovariance D q ω.1).trace / (D.N : ℝ)^2 := by
  rw [V,covarianceMatrix,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul]
  simp only [smul_eq_mul,div_eq_mul_inv]
  ring

theorem covarianceMatrix_symm (D : Trial) (q : Level) (ω : Path.Point D) (i j : Fin D.N) :
    covarianceMatrix D q ω i j = covarianceMatrix D q ω j i := by
  simp only [covarianceMatrix,Matrix.smul_apply,spinCovariance]
  have he : (∑ σ : Configuration D.N, Paper.spinSign (σ i)*Paper.spinSign (σ j)*restartSpinWeight D q ω.1 σ) =
      ∑ σ : Configuration D.N, Paper.spinSign (σ j)*Paper.spinSign (σ i)*restartSpinWeight D q ω.1 σ :=
    Finset.sum_congr rfl fun σ _ => by ring
  rw [he,mul_comm (spinMean D q ω.1 j) (spinMean D q ω.1 i)]

theorem V_eq_sum (D : Trial) (q : Level) (ω : Path.Point D) :
    V D q ω = ∑ i : Fin D.N, ∑ j : Fin D.N, (covarianceMatrix D q ω i j)^2 := by
  simp only [V,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← covarianceMatrix_symm D q ω i j,pow_two]

theorem V_nonneg (D : Trial) (q : Level) (ω : Path.Point D) : 0 ≤ V D q ω := by
  rw [V_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem measurable_covarianceMatrix (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (fun z : Level × Path.Point D => covarianceMatrix D z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  have h := jointRestartCovariance_of_deps shiftedRestartSpinContinuity_of_deps D hρ i j
  let T : Level × Path.Point D → Level × Sample D := fun z => (z.1,z.2)
  have hT : Measurable T := measurable_fst.prodMk ((Path.measurable_sample D).comp measurable_snd)
  have hC : Measurable (fun z : Level × Path.Point D => spinCovariance D z.1 z.2.1 i j) := h.comp hT
  change Measurable (fun z : Level × Path.Point D => (D.N:ℝ)⁻¹ * spinCovariance D z.1 z.2.1 i j)
  exact hC.const_mul _

theorem measurable_V (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (fun z : Level × Path.Point D => V D z.1 z.2) := by
  simp_rw [V_eq_sum]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_covarianceMatrix D hρ))).pow_const 2

end
end SKSharp.Energy
