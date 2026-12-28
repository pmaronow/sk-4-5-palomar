module
public import SX.Long.Statements.Projection

namespace SKSharp.Long.Proofs

open SKSharp.Long SKUpper MeasureTheory Set

private theorem log2_coeff_le (d j : ℕ) (hj : j + 1 ≤ 2 ^ (2 * d) + 2) :
    Nat.log2 (j + 1) + 1 ≤ 2 * d + 3 := by
  have hpos : 0 < 2 ^ (2 * d) := by positivity
  have h4 : 2 ^ (2 * d + 2) = 2 ^ (2 * d) * 4 := by
    rw [pow_add]; norm_num
  have hlt : j + 1 < 2 ^ (2 * d + 2) := by
    rw [h4]
    generalize 2 ^ (2 * d) = P at *
    omega
  have hlog : Nat.log2 (j + 1) < 2 * d + 2 := (Nat.log2_lt (by omega)).2 hlt
  omega

private theorem quad_core (X a t s E R : ℝ) (_hX : 0 ≤ X) (ha0 : 0 ≤ a)
    (ha : a ≤ 2 * t + 3) (ht : 64 ≤ t) (_hs : 0 ≤ s) (hR : s ^ 2 = R)
    (hE : E ≤ 8 * R) (h : X ^ 2 ≤ a * (t ^ 2 * s) * X + E) :
    X ^ 2 ≤ t ^ 8 * R := by
  subst hR
  have h2 : X ^ 2 ≤ a * (t ^ 2 * s) * X + 8 * s ^ 2 := le_trans h (by linarith)
  have key : X ^ 2 ≤ ((a * t ^ 2) ^ 2 + 16) * s ^ 2 := by
    nlinarith [sq_nonneg (X - a * t ^ 2 * s)]
  have ha2 : a ^ 2 ≤ (2 * t + 3) ^ 2 := by
    nlinarith
  have h4 : (0:ℝ) ≤ t ^ 4 := by positivity
  have hc : (2 * t + 3) ^ 2 ≤ 9 * t ^ 2 := by
    nlinarith
  have hA : a ^ 2 * t ^ 4 ≤ 9 * t ^ 6 := by
    nlinarith [mul_le_mul_of_nonneg_right ha2 h4, mul_le_mul_of_nonneg_right hc h4]
  have h6 : (0:ℝ) ≤ t ^ 6 := by positivity
  have ht1 : (1:ℝ) ≤ t := by linarith
  have h1 : (1:ℝ) ≤ t ^ 6 := one_le_pow₀ ht1
  have ht2 : (64:ℝ) ≤ t ^ 2 := by nlinarith
  have h8 : t ^ 8 = t ^ 6 * t ^ 2 := by ring
  have hB : (a * t ^ 2) ^ 2 + 16 ≤ t ^ 8 := by
    have e : (a * t ^ 2) ^ 2 = a ^ 2 * t ^ 4 := by ring
    rw [e, h8]
    nlinarith [mul_le_mul_of_nonneg_left ht2 h6]
  have hfin : ((a * t ^ 2) ^ 2 + 16) * s ^ 2 ≤ t ^ 8 * s ^ 2 :=
    mul_le_mul_of_nonneg_right hB (sq_nonneg s)
  linarith

public theorem Precision : SKSharp.Long.PrecisionStatement := by
  unfold SKSharp.Long.PrecisionStatement
  intro D i t hB χ hL L X hL0 hX0 j hj hbill

  have hpow : ((precision D)⁻¹) ^ 2 = ((2 ^ (2 * depth D.N) : ℕ) : ℝ) := by
    unfold precision
    rw [inv_inv]
    push_cast
    ring
  rw [hpow, Nat.ceil_natCast] at hj
  have hcoef := log2_coeff_le (depth D.N) j hj

  have hcoefR : ((Nat.log2 (j + 1) + 1 : ℕ) : ℝ) ≤ 2 * t + 3 := by
    have h : ((Nat.log2 (j + 1) + 1 : ℕ) : ℝ) ≤ ((2 * depth D.N + 3 : ℕ) : ℝ) := by
      exact_mod_cast hcoef
    have h2 : ((2 * depth D.N + 3 : ℕ) : ℝ) = 2 * (depth D.N : ℝ) + 3 := by
      push_cast; ring
    have hc := hB.count
    linarith
  have hm0 : (0:ℝ) ≤ χ.real univ := ENNReal.toReal_nonneg
  have hv0 : 0 < bandValue D.s i := hB.v.1
  have hv1 : bandValue D.s i ≤ 1 := hB.v.2
  have hmv : χ.real univ ≤ bandValue D.s i := hL.small
  have hmass : 0 < mass D := hB.pos
  have hmesh : 2 * mass D ≤ (2:ℝ) ^ depth D.N := hB.mesh
  have hmne : mass D ≠ 0 := hmass.ne'
  have hvne : bandValue D.s i ≠ 0 := hv0.ne'
  have hRdef : rate D i χ L = L ^ 2 * χ.real univ / (mass D * bandValue D.s i) := rfl
  have hR0 : 0 ≤ rate D i χ L := by
    rw [hRdef]
    exact div_nonneg (mul_nonneg (sq_nonneg L) hm0) (mul_nonneg hmass.le hv0.le)
  have hp0 : (0:ℝ) < (2:ℝ) ^ depth D.N := by positivity
  have hq0 : (0:ℝ) ≤ ((2:ℝ) ^ depth D.N)⁻¹ := by positivity
  have hq : ((2:ℝ) ^ depth D.N)⁻¹ * (2:ℝ) ^ depth D.N = 1 := inv_mul_cancel₀ hp0.ne'

  have hpm : ((2:ℝ) ^ depth D.N)⁻¹ * mass D ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hmesh hq0]

  have hmv1 : χ.real univ * bandValue D.s i ≤ 1 :=
    le_trans (mul_le_mul (le_trans hmv hv1) hv1 hv0.le zero_le_one) (by norm_num)
  have hmvnn : 0 ≤ χ.real univ * bandValue D.s i := mul_nonneg hm0 hv0.le
  have hpm2 : ((2:ℝ) ^ depth D.N)⁻¹ * mass D * (χ.real univ * bandValue D.s i) ≤ 1 / 2 := by
    have := mul_le_mul hpm hmv1 hmvnn (by norm_num)
    linarith

  have hEeq : ((2:ℝ) ^ depth D.N)⁻¹ * (4 * L) * (4 * L * χ.real univ) * χ.real univ
      = 16 * (((2:ℝ) ^ depth D.N)⁻¹ * mass D * (χ.real univ * bandValue D.s i))
        * rate D i χ L := by
    rw [hRdef]
    field_simp
    ring
  have hE : ((2:ℝ) ^ depth D.N)⁻¹ * (4 * L) * (4 * L * χ.real univ) * χ.real univ
      ≤ 8 * rate D i χ L := by
    rw [hEeq]
    nlinarith [mul_le_mul_of_nonneg_right hpm2 hR0]
  unfold bill pinRadius precision at hbill
  exact quad_core X _ t _ _ _ hX0 (Nat.cast_nonneg _) hcoefR hB.large
    (Real.sqrt_nonneg _) (Real.sq_sqrt hR0) hE hbill

end SKSharp.Long.Proofs
