module
public import SX.EarlyLong.Statements.Geometry

namespace SKSharp.EarlyLong.Proofs

private theorem one_le_site_L (s : SKSharp.EL.Site) : 1 ≤ s.L := by
  show 1 ≤ 1 + Real.log (2 + ((s.D.N : ℕ) : ℝ))
  have h0 : (0 : ℝ) ≤ ((s.D.N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log (2 + ((s.D.N : ℕ) : ℝ)) :=
    Real.log_nonneg (by linarith)
  linarith

public theorem Cutoff : SKSharp.EL.CutoffStatement := by
  intro s k A hk hA
  have hL : 1 ≤ s.L := one_le_site_L s
  have hL0 : 0 < s.L := lt_of_lt_of_le zero_lt_one hL
  have hE : (1 : ℝ) ≤ 2000 * (k + 1) := by linarith
  have h1 : s.L ≤ s.L ^ (2000 * (k + 1)) := by
    have h := Real.rpow_le_rpow_of_exponent_le hL hE
    rwa [Real.rpow_one] at h
  refine ⟨h1.trans hA, ?_⟩
  have hpow : (s.L ^ (2000 * (k + 1))) ^ (1 / 2000 : ℝ) ≤ A ^ (1 / 2000 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) hA (by norm_num)
  rw [← Real.rpow_mul hL0.le] at hpow
  have e : 2000 * (k + 1) * (1 / 2000 : ℝ) = k + 1 := by ring
  rw [e] at hpow
  have hk1 : s.L ^ k ≤ s.L ^ (k + 1) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  exact hk1.trans hpow

end SKSharp.EarlyLong.Proofs
