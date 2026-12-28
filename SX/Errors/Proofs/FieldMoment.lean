module
public import SX.Errors.Statements.Scalar

open MeasureTheory

namespace SKSharp.Errors.Proofs

public theorem FieldMoment : SKSharp.ErrFieldMomentStatement := by
  intro β hβ μ q n
  unfold SKSharp.errOddCap
  have hB : ∀ x : ℝ, ‖SKSharp.errFieldCap β n x‖ ≤ 1 := by
    intro x
    unfold SKSharp.errFieldCap
    have hnn : 0 ≤ min 1 ((SKSharp.Scalar.scalarTreeSlopeCap β n)^2*x^2) :=
      le_min zero_le_one (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact min_le_left _ _
  have hF : Measurable (SKSharp.errFieldCap β n) := by
    unfold SKSharp.errFieldCap
    apply Continuous.measurable
    fun_prop
  rw [SKSharp.Scalar.scalarTransition_root_expectation β hβ μ q hF hB]
  simp_rw [← SKSharp.Thermal.scalarField_eq_optimalStateReal β hβ μ q]
  obtain ⟨hI, hM⟩ := SKSharp.Thermal.scalarField_secondMoment β hβ μ q
  refine le_trans (integral_mono_of_nonneg
    (g := fun ω => (SKSharp.Scalar.scalarTreeSlopeCap β n)^2
      * (SKSharp.Thermal.scalarField β μ q ω)^2) ?_ (hI.const_mul _) ?_) ?_
  · refine Filter.Eventually.of_forall fun ω => ?_
    show (0:ℝ) ≤ SKSharp.errFieldCap β n (SKSharp.Thermal.scalarField β μ q ω)
    unfold SKSharp.errFieldCap
    exact le_min zero_le_one (by positivity)
  · refine Filter.Eventually.of_forall fun ω => ?_
    show SKSharp.errFieldCap β n (SKSharp.Thermal.scalarField β μ q ω)
      ≤ (SKSharp.Scalar.scalarTreeSlopeCap β n)^2 * (SKSharp.Thermal.scalarField β μ q ω)^2
    unfold SKSharp.errFieldCap
    exact min_le_right _ _
  · rw [integral_const_mul]
    have h := mul_le_mul_of_nonneg_left hM (sq_nonneg (SKSharp.Scalar.scalarTreeSlopeCap β n))
    refine h.trans (le_of_eq ?_)
    ring

end SKSharp.Errors.Proofs
