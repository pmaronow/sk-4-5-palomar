module
public import SX.EarlyLong.Statements.Cubic
public import ExactOrder
public import UWindowScale

namespace SKSharp.EarlyLong.Proofs

private theorem width_core (r A B M Δ R v : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hR : 1 ≤ R) (hB : 1 ≤ B) (hA : 1 ≤ A) (hAr : A ≤ r ^ (-(7/20:ℝ)))
    (hM : M = B * A / r ^ 3) (hsmall : Δ ≤ R * M ^ (-(2/15:ℝ)))
    (hhigh : A ^ (-(501/500:ℝ)) ≤ v) : Δ / v ≤ R := by
  have hA0 : 0 < A := by linarith
  have hpos : 0 < r ^ (-(3:ℝ)) := Real.rpow_pos_of_pos hr0 _
  have hr3 : r ^ (-(3:ℝ)) = 1 / r ^ 3 := by
    rw [Real.rpow_neg hr0.le, one_div, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  have hMlow : r ^ (-(3:ℝ)) ≤ M := by
    rw [hr3, hM]
    have hc : (0:ℝ) < r ^ 3 := pow_pos hr0 3
    have hBA : (1:ℝ) ≤ B * A := by nlinarith
    exact div_le_div_of_nonneg_right hBA hc.le
  have h1 : M ^ (-(2/15:ℝ)) ≤ r ^ (2/5:ℝ) := by
    have h := Real.rpow_le_rpow_of_nonpos hpos hMlow (by norm_num : -(2/15:ℝ) ≤ 0)
    rw [← Real.rpow_mul hr0.le,
      show (-(3:ℝ)) * (-(2/15:ℝ)) = 2/5 by norm_num] at h
    exact h
  have h2 : r ^ (3507/10000:ℝ) ≤ A ^ (-(501/500:ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos hA0 hAr (by norm_num : -(501/500:ℝ) ≤ 0)
    rw [← Real.rpow_mul hr0.le,
      show (-(7/20:ℝ)) * (-(501/500:ℝ)) = 3507/10000 by norm_num] at h
    exact h
  have h3 : r ^ (2/5:ℝ) ≤ r ^ (3507/10000:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num)
  have hkey : r ^ (2/5:ℝ) ≤ v := h3.trans (h2.trans hhigh)
  have hv0 : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hr0 _) (h3.trans (h2.trans hhigh))
  have hR0 : 0 ≤ R := by linarith
  rw [div_le_iff₀ hv0]
  calc Δ ≤ R * M ^ (-(2/15:ℝ)) := hsmall
    _ ≤ R * r ^ (2/5:ℝ) := mul_le_mul_of_nonneg_left h1 hR0
    _ ≤ R * v := mul_le_mul_of_nonneg_left hkey hR0

public theorem CubicWidth : SKSharp.EL.CubicWidthStatement := by
  intro β R far hβ hR x
  have hn : 0 < x.s.D.N := x.s.D.positiveSize
  have hr0 : 0 < SKSharp.radius x.s.D.N := SKSharp.radius_pos hn
  have hr1 : SKSharp.radius x.s.D.N ≤ 1 := SKSharp.radius_le hn
  have hh : 0 < SKUpper.hardStart x.s.D.N := pow_pos hr0 2
  have hA : 1 ≤ x.s.D.ρ / SKUpper.hardStart x.s.D.N := (one_le_div hh).mpr x.start
  have hM : x.s.M = x.s.D.β ^ 2 * (x.s.D.ρ / SKUpper.hardStart x.s.D.N) /
      (SKSharp.radius x.s.D.N) ^ 3 :=
    SKSharp.UpperFlank.physical_clockMass (D := x.s.D) (n := x.s.D.N) hn rfl
  have hB : 1 ≤ x.s.D.β ^ 2 := by
    rw [x.temp]
    nlinarith
  exact width_core (SKSharp.radius x.s.D.N) (x.s.D.ρ / SKUpper.hardStart x.s.D.N)
    (x.s.D.β ^ 2) x.s.M x.Δ R (SKUpper.bandValue x.s.D.s x.i) hr0 hr1 hR hB hA x.span hM
    x.small x.high

end SKSharp.EarlyLong.Proofs
