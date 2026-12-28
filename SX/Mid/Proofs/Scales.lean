module
public import SX.Mid.Statements.Trial

namespace SKSharp.Mid.Proofs

open SKUpper

private theorem index_le_logb {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {i : ℕ}
    (hi : i ∈ cutBandIndices s) : (i : ℝ) ≤ Real.logb 2 s⁻¹ := by
  unfold cutBandIndices at hi
  rw [Finset.mem_range] at hi
  have hx : 0 ≤ Real.logb 2 s⁻¹ :=
    Real.logb_nonneg (by norm_num) ((one_le_inv₀ hs).2 hs1)
  have h1 : i ≤ ⌊Real.logb 2 s⁻¹⌋₊ := by omega
  exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hx)

private theorem bandValue_le_one {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {i : ℕ}
    (hi : i ∈ cutBandIndices s) : (2:ℝ) ^ i * s ≤ 1 := by
  have hi' := index_le_logb hs hs1 hi
  have hpow : (2:ℝ) ^ (i:ℝ) ≤ (2:ℝ) ^ (Real.logb 2 s⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hi'
  rw [Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hs),
    Real.rpow_natCast] at hpow
  calc (2:ℝ) ^ i * s ≤ s⁻¹ * s := mul_le_mul_of_nonneg_right hpow hs.le
    _ = 1 := inv_mul_cancel₀ hs.ne'

public theorem Scales : SKSharp.MidScalesStatement := by
  unfold SKSharp.MidScalesStatement
  filter_upwards [SKSharp.eventual_logSize_le_relative_rpow
    (show (0:ℝ) < 7/20 by norm_num) (show (0:ℝ) < 1 by norm_num)
    (show (0:ℝ) ≤ 1 by norm_num)] with n hn
  intro D hN hLate
  subst hN
  intro A
  have hL : (SKSharp.radius D.N) ^ (-(7/20:ℝ)) ≤ A := hLate
  have hA : logSize D.N ≤ A := by
    have h := hn A hL
    simp only [Real.rpow_one] at h
    exact h
  refine ⟨hA, ?_⟩
  intro i hi
  unfold SKSharp.nativeHighBandIndices at hi
  obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hi
  have hs0 : 0 < D.s := D.floorRange.1
  have hs1 : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
  refine ⟨le_of_lt hlt, ?_⟩
  exact bandValue_le_one hs0 hs1 hmem

end SKSharp.Mid.Proofs
