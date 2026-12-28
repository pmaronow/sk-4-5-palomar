module
public import LowerConditionalSquare
public import LowerMeanSquareLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped MatrixOrder InnerProductSpace

namespace SKSharp.Path
noncomputable section

theorem covarianceForm_smul (D : Trial) (q : Level) (c : ℝ) (v : Field D.N) (ω : Point D) :
    covarianceForm D q (c • v) ω = c^2*covarianceForm D q v ω := by
  unfold covarianceForm
  rw [← mul_div_assoc]
  congr 1
  simp only [PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem meanSquareBudget_le_covarianceForm (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) :
    ∀ᵐ ω ∂law D, ∀ q : Level,
      LowerMeanSquare.measureBudget D.profile.val D.β (oldTime D) (oldTimeBound D) q ω.1 ≤
        covarianceForm D q (x D q ω) ω := by
  have h := (native.spin.2.1 D hN hρ).2.2.2
  have hn : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  change ∀ᵐ ω ∂law D, ∀ q : Level, _ at h
  filter_upwards [h] with ω hω q
  let v := spinMean D q ω.1
  have hmat := (hω q).2.2.1.dotProduct_mulVec_nonneg (fun i => v i)
  rw [real_matrix_quadratic_eq_sum] at hmat
  simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib] at hmat
  have hquad : vectorMeasureHessianQuadratic D.profile.val D.β (oldTime D) (oldTimeBound D) q v ω.1 ≤
      ∑ i : Fin D.N, ∑ j : Fin D.N, spinCovariance D q ω.1 i j*v i*v j := by
    rw [vectorMeasureHessianMatrix_quadratic]
    exact sub_nonneg.mp hmat
  have he : x D q ω = (Real.sqrt (D.N:ℝ))⁻¹ • v := rfl
  rw [he,covarianceForm_smul,inv_pow,Real.sq_sqrt hn.le]
  unfold LowerMeanSquare.measureBudget covarianceForm
  change vectorMeasureHessianQuadratic D.profile.val D.β (oldTime D) (oldTimeBound D) q v ω.1 /
      (D.N:ℝ)^2 ≤ (D.N:ℝ)⁻¹ * ((∑ i : Fin D.N, ∑ j : Fin D.N,
        spinCovariance D q ω.1 i j*v i*v j)/(D.N:ℝ))
  exact (div_le_div_of_nonneg_right hquad (sq_nonneg (D.N:ℝ))).trans_eq (by field_simp)

end
end SKSharp.Path
