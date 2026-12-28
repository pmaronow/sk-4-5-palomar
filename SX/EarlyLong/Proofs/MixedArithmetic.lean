module
public import SX.EarlyLong.Statements.Mixed

namespace SKSharp.EarlyLong.Proofs

open SKSharp.EL

private theorem arith_logSize_ge_one (N : ℕ) : 1 ≤ SKUpper.logSize N := by
  unfold SKUpper.logSize
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h : 0 ≤ Real.log (2 + (N : ℝ)) := Real.log_nonneg (by linarith)
  linarith

private theorem arith_site_L_ge_one (s : SKSharp.EL.Site) : 1 ≤ s.L := by
  unfold SKSharp.EL.Site.L
  exact arith_logSize_ge_one s.D.N

private theorem arith_site_M_nonneg (s : SKSharp.EL.Site) : 0 ≤ s.M := by
  unfold SKSharp.EL.Site.M SKUpper.clockMass SKUpper.fieldSpeed
  have hρ : 0 < s.D.ρ := (Set.mem_Ioo.mp s.time).1
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ.le)

private theorem arith_key (L K c k e b : ℝ) (hL : 1 ≤ L) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hb : K * (8 * c + 2 * k ^ 2) ≤ b) (he : e ≤ b) (hk : 2 * k ≤ b) :
    K * (8 * (c * L ^ e) + 2 * (k * L ^ k) ^ 2) ≤ b * L ^ b := by
  have hL0 : 0 < L := by linarith
  have hsq : (k * L ^ k) ^ 2 = k ^ 2 * L ^ (k + k) := by
    rw [Real.rpow_add hL0, mul_pow]
    ring
  have hLe : L ^ e ≤ L ^ b := Real.rpow_le_rpow_of_exponent_le hL he
  have hLkk : L ^ (k + k) ≤ L ^ b := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hLb : 0 ≤ L ^ b := Real.rpow_nonneg hL0.le b
  have hA1 : c * L ^ e ≤ c * L ^ b := mul_le_mul_of_nonneg_left hLe hc
  have hA2 : k ^ 2 * L ^ (k + k) ≤ k ^ 2 * L ^ b :=
    mul_le_mul_of_nonneg_left hLkk (sq_nonneg k)
  have hstep : 8 * (c * L ^ e) + 2 * (k * L ^ k) ^ 2 ≤ (8 * c + 2 * k ^ 2) * L ^ b := by
    have hexp : (8 * c + 2 * k ^ 2) * L ^ b = 8 * (c * L ^ b) + 2 * (k ^ 2 * L ^ b) := by
      ring
    rw [hexp, hsq]
    linarith
  have h1 : K * (8 * (c * L ^ e) + 2 * (k * L ^ k) ^ 2) ≤ K * ((8 * c + 2 * k ^ 2) * L ^ b) :=
    mul_le_mul_of_nonneg_left hstep hK
  have h2 : K * ((8 * c + 2 * k ^ 2) * L ^ b) = (K * (8 * c + 2 * k ^ 2)) * L ^ b := by
    ring
  have h3 : (K * (8 * c + 2 * k ^ 2)) * L ^ b ≤ b * L ^ b :=
    mul_le_mul_of_nonneg_right hb hLb
  linarith

public theorem MixedArithmetic : SKSharp.EL.MixedArithmeticStatement := by
  intro β A k c e hβ hA _hk hc
  have hβ0 : 0 ≤ β := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hK : 0 ≤ β ^ 4 * 22 ^ 4 * A :=
    mul_nonneg (mul_nonneg (pow_nonneg hβ0 4) (by norm_num)) hA0
  obtain ⟨b, hb1, heb, hkb, hKb⟩ : ∃ b : ℝ, 1 ≤ b ∧ e ≤ b ∧ 2 * k ≤ b ∧
      (β ^ 4 * 22 ^ 4 * A) * (8 * c + 2 * k ^ 2) ≤ b :=
    ⟨max 1 (max e (max (2 * k) ((β ^ 4 * 22 ^ 4 * A) * (8 * c + 2 * k ^ 2)))),
      le_max_left _ _,
      le_trans (le_max_left e _) (le_max_right _ _),
      le_trans (le_trans (le_max_left (2 * k) _) (le_max_right e _)) (le_max_right _ _),
      le_trans (le_max_right (2 * k) _) (le_trans (le_max_right e _) (le_max_right _ _))⟩
  refine ⟨b, hb1, fun s => ?_⟩
  have hL := arith_site_L_ge_one s
  have hM := arith_site_M_nonneg s
  have key := arith_key s.L (β ^ 4 * 22 ^ 4 * A) c k e b hL hK hc hKb heb hkb
  unfold SKSharp.EL.mixedCost SKSharp.EL.rate
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right key hM

end SKSharp.EarlyLong.Proofs
