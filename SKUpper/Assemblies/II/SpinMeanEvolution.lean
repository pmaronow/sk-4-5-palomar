module
public import SKUpper.Statements.II.SpinMomentsBrackets

@[expose] public section
noncomputable section
open Set MeasureTheory QuantitativeFollowup

namespace SKUpper

theorem spinMomentsBracketsMeanEvolution_of_base :
    SpinMomentsBracketsMeanEvolutionStatement := by
  intro D _ htime
  have ht : oldTime D ∈ Ico (0 : ℝ) 1 :=
    ⟨by unfold oldTime; linarith [D.timeRange.2], by unfold oldTime; linarith⟩
  obtain ⟨f, hf, heq, hderiv⟩ :=
    (foundation_martingale_contact D.positiveSize D.β D.positiveBeta D.s D.floorRange
      (oldTime D) ht D.profile.val D.profile.property).mean_C1_extension
  have hvalue (q : Level) : f q = expectedSelfOverlap D q := by
    rw [heq, expectedSelfOverlap]
    exact integral_vectorSelfOverlap_eq_mean D.positiveSize D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
  have hN : (D.N : ℝ) ≠ 0 := by exact_mod_cast D.positiveSize.ne'
  have hc : 0 < clockMass D.N D.β D.ρ := by
    exact mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) htime)
  have hcoefficient (q : Level) :
      (1 - oldTime D) * D.β^2 / (D.N : ℝ) *
        (∫ z, (spinHessian D q z.1 * spinHessian D q z.1).trace ∂physicalLaw D) =
      clockMass D.N D.β D.ρ * meanHessianSquare D q := by
    unfold meanHessianSquare clockMass fieldSpeed oldTime
    field_simp
    ring
  have hslope (q : Level) :
      HasDerivAt f (clockMass D.N D.β D.ρ * meanHessianSquare D q) (q : ℝ) := by
    rw [← hcoefficient]
    exact hderiv q
  refine ⟨?_, ?_, ?_, f, hf, hvalue, hslope⟩
  · have he : meanHessianSquare D =
        fun q : Level => deriv f (q : ℝ) / clockMass D.N D.β D.ρ := by
      funext q
      rw [(hslope q).deriv]
      field_simp
    rw [he]
    exact ((hf.continuous_deriv (by norm_num)).comp continuous_subtype_val).div_const _
  · exact vectorMeanOverlap_monotone D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht.2
  · exact vectorMeanOverlap_zero D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

end SKUpper
