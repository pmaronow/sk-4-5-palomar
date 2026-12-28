module
public import SKUpper.Statements.I.QuantileTangent
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

theorem quantileTangentFloor_of_deps :
    QuantileTangentFreePositionVelocityStatement →
    QuantileTangentOrderedPositionUpdateStatement →
    QuantileTangentCompensatorReceiptStatement →
    QuantileTangentFloorStatement := by
  intro velocity ordered compensator
  intro D μ
  by_cases htime : 0 < D.ρ
  · obtain ⟨path, hpath, hderiv⟩ := velocity D μ htime
    have hconc := ordered D μ path htime hpath
    have ht := hconc.slope_le_of_hasDerivWithinAt
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) zero_lt_one (hderiv path hpath)
    rw [slope_def_field, hpath.1, hpath.2.1] at ht
    simp only [sub_zero, div_one] at ht
    have hself : atProfile D D.profile = D := by cases D; rfl
    rw [hself] at ht
    rw [compensator.2 D μ]
    linarith only [ht]
  · have hzero : D.ρ = 0 := le_antisymm (le_of_not_gt htime) D.timeRange.1
    have heq : trialValue (atProfile D μ) = trialValue D := by
      simp only [trialValue, atProfile, hzero, fieldFunctional, sub_zero]
      rw [QuantitativePaper.vectorMeasureFunctional_one _ _ _ _ D.floorRange.1.ne',
        QuantitativePaper.vectorMeasureFunctional_one _ _ _ _ D.floorRange.1.ne']
    rw [heq, sub_self, hzero]
    simp [fieldSpeed]

theorem quantileTangent_of_deps :
    QuantileTangentFloorStatement →
    QuantileTangentUnrestrictedScalarEndpointStatement →
    QuantileTangentStatement :=
  fun floor scalar => ⟨floor, scalar⟩

end SKUpper
