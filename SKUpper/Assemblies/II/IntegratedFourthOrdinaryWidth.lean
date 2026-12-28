module
public import SKUpper.Statements.II.IntegratedFourth
public import FRSB.ParisiMinimizer

@[expose] public section
namespace SKUpper

theorem integratedFourthOrdinaryWidth :
    IntegratedFourthOrdinaryWidthStatement := by
  intro β CΔ _ hC
  refine ⟨3 * CΔ, by linarith, ?_⟩
  intro D K _ _ hfloor v hv
  have vpos : 0 < v := D.floorRange.1.trans_le hv
  have logLower : 1 ≤ logSize D.N := by
    unfold logSize
    have h : 1 ≤ 2 + (D.N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) D.N]
    linarith [Real.log_nonneg h]
  have excessNonneg : 0 ≤ scalarExcess D.β D.profile.val := by
    unfold scalarExcess
    rw [← FRSB.parisiMinimizer_value D.β 0]
    exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal D.β 0 D.profile.val)
  let Ω := rootWidthTerm D.β D.profile.val
  have hΩ : 0 ≤ Ω :=
    le_min zero_le_one (Real.rpow_nonneg excessNonneg _)
  have hfactor : 1 ≤ CΔ * logSize D.N ^ CΔ :=
    one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow logLower (by linarith))
  have hmean : 1 ≤ 1 + Ω / v := by linarith [div_nonneg hΩ vpos.le]
  have sumBound : (D.s + Ω + (D.N : ℝ)⁻¹) / v ≤ 2 * (1 + Ω / v) := by
    rw [add_div, add_div]
    have floorDiv : D.s / v ≤ 1 := (div_le_one vpos).mpr hv
    have sizeDiv : (D.N : ℝ)⁻¹ / v ≤ 1 := (div_le_one vpos).mpr (hfloor.trans hv)
    linarith
  change 1 + (CΔ * logSize D.N ^ CΔ * (D.s + Ω + (D.N : ℝ)⁻¹)) / v ≤
    3 * CΔ * logSize D.N ^ (3 * CΔ) * (1 + Ω / v)
  rw [mul_div_assoc]
  calc
    _ ≤ 1 + (CΔ * logSize D.N ^ CΔ) * (2 * (1 + Ω / v)) := by gcongr
    _ ≤ 3 * CΔ * logSize D.N ^ CΔ * (1 + Ω / v) := by
      have := one_le_mul_of_one_le_of_one_le hfactor hmean
      linarith
    _ ≤ _ := by
      have hpow : logSize D.N ^ CΔ ≤ logSize D.N ^ (3 * CΔ) :=
        Real.rpow_le_rpow_of_exponent_le logLower (by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith))
        (by linarith)

end SKUpper
