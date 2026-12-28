module
public import SX.Mid.Statements.Cone

namespace SKSharp.Mid.Proofs

private theorem cone_core (z L R : ℝ) (hz : 0 ≤ z) (hR : 1 + z ≤ R) (hL : 1 ≤ L) :
    1 + z * L ≤ R * L ^ R := by
  have hR1 : 1 ≤ R := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hexp : L ^ (1:ℝ) ≤ L ^ R := Real.rpow_le_rpow_of_exponent_le hL hR1
  rw [Real.rpow_one] at hexp
  have hexpand : (1 + z) * L = L + z * L := by ring
  have h2 : 1 + z * L ≤ (1 + z) * L := by linarith
  have h3 : (1 + z) * L ≤ R * L := mul_le_mul_of_nonneg_right hR hL0
  have h4 : R * L ≤ R * L ^ R := mul_le_mul_of_nonneg_left hexp (by linarith)
  linarith

public theorem ConeCost : SKSharp.MidConeCostStatement := by
  intro β far _ _ c
  refine ⟨1 + Real.sqrt (2 * c), ?_, ?_⟩
  · have := Real.sqrt_nonneg (2 * c)
    linarith
  · intro R hR L hL
    exact cone_core (Real.sqrt (2 * c)) L R (Real.sqrt_nonneg _) hR hL

end SKSharp.Mid.Proofs
