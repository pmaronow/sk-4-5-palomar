module
public import SKPortable.Ledger

@[expose] public section

public theorem SKPortable.W.K_P_VI_portableSublinearAbsorption_143770b86a8b.main :
    SKPortable.SublinearAbsorptionStatement := by
  constructor
  · intro x A B p hx hA hB hp hp1 hineq
    by_cases hsmall : x ≤ 2 * A
    · exact hsmall.trans (le_max_left _ _)
    · have hlarge : 2 * A < x := lt_of_not_ge hsmall
      have hxpos : 0 < x := lt_of_le_of_lt (mul_nonneg (by norm_num) hA) hlarge
      have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hxpos p
      have hhalf : x / 2 ≤ B * x ^ p := by
        linarith
      have hratio : x / x ^ p ≤ 2 * B := by
        apply (div_le_iff₀ hxp).2
        nlinarith
      have hq : 0 < 1 - p := by linarith
      have hpow : x ^ (1 - p) ≤ 2 * B := by
        rw [Real.rpow_sub hxpos 1 p, Real.rpow_one]
        exact hratio
      have hfinal : x ≤ (2 * B) ^ (1 - p)⁻¹ :=
        (Real.le_rpow_inv_iff_of_pos hx (mul_nonneg (by norm_num) hB) hq).2 hpow
      have hfinal' : x ≤ (2 * B) ^ (1 / (1 - p)) := by
        simpa [div_eq_mul_inv] using hfinal
      exact hfinal'.trans (le_max_right _ _)
  · intro x C L d p hx hC hL hd hp hp1 hineq
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hxpos p
    have hxp1 : 1 ≤ x ^ p := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hx hp.le
      simpa using h
    have hsum : 1 + x ^ p ≤ 2 * x ^ p := by linarith
    have hLnonneg : 0 ≤ L := le_trans (by norm_num) hL
    have hcoef : 0 ≤ C * L ^ d := mul_nonneg hC (Real.rpow_nonneg hLnonneg d)
    have hprod : x ≤ 2 * C * L ^ d * x ^ p := by
      calc
        x ≤ C * L ^ d * (1 + x ^ p) := hineq
        _ ≤ C * L ^ d * (2 * x ^ p) := mul_le_mul_of_nonneg_left hsum hcoef
        _ = 2 * C * L ^ d * x ^ p := by ring
    have hratio : x / x ^ p ≤ 2 * C * L ^ d := by
      apply (div_le_iff₀ hxp).2
      nlinarith
    have hq : 0 < 1 - p := by linarith
    have hpow : x ^ (1 - p) ≤ 2 * C * L ^ d := by
      rw [Real.rpow_sub hxpos 1 p, Real.rpow_one]
      exact hratio
    have hfinal : x ≤ (2 * C * L ^ d) ^ (1 - p)⁻¹ :=
      (Real.le_rpow_inv_iff_of_pos (le_of_lt hxpos)
        (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg hLnonneg d)) hq).2 hpow
    have hfactor : (2 * C * L ^ d) ^ (1 - p)⁻¹ =
        (2 * C) ^ (1 - p)⁻¹ * L ^ (d / (1 - p)) := by
      rw [show 2 * C * L ^ d = (2 * C) * (L ^ d) by ring,
        Real.mul_rpow (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg hLnonneg d),
        ← Real.rpow_mul hLnonneg d ((1 - p)⁻¹)]
      congr 2
    rw [hfactor] at hfinal
    simpa [div_eq_mul_inv] using hfinal
