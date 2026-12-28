module
public import SX.Errors.Statements.Products

namespace SKSharp.Errors.Proofs

open MeasureTheory

private theorem sq_real_norm (y : ℝ) : ‖y ^ 2‖ = y ^ 2 :=
  Real.norm_of_nonneg (sq_nonneg y)

public theorem ProductDomination : SKSharp.ErrProductDominationStatement := by
  unfold SKSharp.ErrProductDominationStatement
  intro X _ μ D F G B ε hF hG hD hDB hpt
  have hpt1 : ∀ᵐ x ∂μ, (F x) ^ 2 ≤ D x := hpt.mono fun x hx => hx.1
  have hpt2 : ∀ᵐ x ∂μ, (F x - G x) ^ 2 ≤ D x * ε ^ 2 := hpt.mono fun x hx => hx.2
  have hD2 : Integrable (fun x => D x * ε ^ 2) μ := hD.mul_const (ε ^ 2)
  have hF2m : AEStronglyMeasurable (fun x => (F x) ^ 2) μ :=
    (hF.pow_const 2).aestronglyMeasurable
  have hFG2m : AEStronglyMeasurable (fun x => (F x - G x) ^ 2) μ :=
    ((hF.sub hG).pow_const 2).aestronglyMeasurable
  have hF2 : Integrable (fun x => (F x) ^ 2) μ :=
    hD.mono' hF2m (hpt1.mono fun x hx => by
      show ‖F x ^ 2‖ ≤ D x
      rw [sq_real_norm]
      exact hx)
  have hFG2 : Integrable (fun x => (F x - G x) ^ 2) μ :=
    hD2.mono' hFG2m (hpt2.mono fun x hx => by
      show ‖(F x - G x) ^ 2‖ ≤ D x * ε ^ 2
      rw [sq_real_norm]
      exact hx)
  unfold SKSharp.errProductSquares
  refine ⟨hF, hG, hF2, ?_, hFG2, ?_⟩
  · exact le_trans (integral_mono_ae hF2 hD hpt1) hDB
  · have h3 : (∫ x, (F x - G x) ^ 2 ∂μ) ≤ ∫ x, D x * ε ^ 2 ∂μ :=
      integral_mono_ae hFG2 hD2 hpt2
    have h4 : (∫ x, D x * ε ^ 2 ∂μ) = (∫ x, D x ∂μ) * ε ^ 2 := by
      rw [integral_mul_const]
    have h5 : (∫ x, D x ∂μ) * ε ^ 2 ≤ B * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hDB (sq_nonneg ε)
    rw [h4] at h3
    exact le_trans h3 h5

end SKSharp.Errors.Proofs
