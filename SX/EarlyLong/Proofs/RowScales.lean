module
public import SX.EarlyLong.Statements.Geometry

namespace SKSharp.EarlyLong.Proofs

private theorem rankWidth_le_width (r A : ℝ) (hr : 0 ≤ r) (hA : 1 ≤ A) :
    SKSharp.rankWidth r A ≤ SKSharp.UpperFlank.width r A := by
  unfold SKSharp.rankWidth SKSharp.UpperFlank.width
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr

private theorem rowScales_aux (N : ℕ) (hN : 0 < N) (ρ : ℝ)
    (hstart : SKUpper.hardStart N ≤ ρ)
    (hspan : ρ / SKUpper.hardStart N ≤ SKSharp.radius N ^ (-(7/20:ℝ))) :
    ρ ≤ SKUpper.stableStart N ∧
      SKSharp.rankWidth (SKSharp.radius N) (ρ / SKUpper.hardStart N) ≤
        SKSharp.UpperFlank.width (SKSharp.radius N) (ρ / SKUpper.hardStart N) := by
  have hr : 0 < SKSharp.radius N := SKSharp.radius_pos hN
  have hr1 : SKSharp.radius N ≤ 1 := SKSharp.radius_le hN
  have hH : SKUpper.hardStart N = SKSharp.radius N ^ 2 := rfl
  have hHpos : 0 < SKUpper.hardStart N := by
    rw [hH]; exact pow_pos hr 2
  have hA1 : 1 ≤ ρ / SKUpper.hardStart N := (one_le_div hHpos).2 hstart
  have hρA : ρ = SKSharp.radius N ^ 2 * (ρ / SKUpper.hardStart N) := by
    rw [hH]
    field_simp
  constructor
  · have hS : SKSharp.radius N ^ (5/6:ℝ) = SKUpper.stableStart N := by
      unfold SKSharp.radius SKUpper.stableStart
      rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ (N:ℝ))]
      norm_num
    rw [← hS]
    calc ρ = SKSharp.radius N ^ 2 * (ρ / SKUpper.hardStart N) := hρA
      _ ≤ SKSharp.radius N ^ 2 * SKSharp.radius N ^ (-(7/20:ℝ)) :=
          mul_le_mul_of_nonneg_left hspan (sq_nonneg _)
      _ = SKSharp.radius N ^ (33/20:ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hr]
          norm_num
      _ ≤ SKSharp.radius N ^ (5/6:ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
  · exact rankWidth_le_width _ _ hr.le hA1

public theorem RowScales : SKSharp.EL.RowScalesStatement := by
  intro β K x
  have hn : 0 < x.D.N := by
    have h : 2 ≤ x.D.N := x.hn
    omega
  exact rowScales_aux x.D.N hn x.D.ρ x.start x.span

end SKSharp.EarlyLong.Proofs
