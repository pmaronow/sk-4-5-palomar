module
public import SKUpper.Statements.II.BandThermalTraceLogSquared

@[expose] public section
namespace SKUpper

theorem bandThermalTrace_of_logSquared :
    BandThermalTraceLogSquaredStatement → BandThermalTraceStatement := by
  intro precise
  refine ⟨precise.1, ?_⟩
  intro β hβ
  obtain ⟨C, hC, bound⟩ := precise.2 β hβ
  let C' := max C 2
  have hC' : 0 < C' := hC.trans_le (le_max_left _ _)
  refine ⟨C', hC', ?_⟩
  intro D hD trial
  have logLower : 1 ≤ logSize D.N := by
    unfold logSize
    have h : 1 ≤ 2 + (D.N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) D.N]
    linarith [Real.log_nonneg h]
  have hpow : logSize D.N ^ 2 ≤ logSize D.N ^ C' := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le logLower (by simp [C'])
  have numerator : C * logSize D.N ^ 2 ≤ C' * logSize D.N ^ C' :=
    mul_le_mul (le_max_left _ _) hpow (sq_nonneg _) hC'.le
  have clockNonneg : 0 ≤ clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) trial.2.2.1.le)
  obtain ⟨pointwise, upperSet⟩ := bound D hD trial
  refine ⟨?_, ?_⟩
  · intro q hq
    exact (pointwise q hq).trans
      (div_le_div_of_nonneg_right numerator (mul_nonneg clockNonneg (sq_nonneg _)))
  · intro v hv
    exact (upperSet v hv).trans
      (div_le_div_of_nonneg_right numerator (mul_nonneg clockNonneg hv.le))

end SKUpper
