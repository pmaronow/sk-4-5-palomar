module
public import SX.Errors.Statements.Growth

namespace SKSharp.Errors.Proofs

private theorem retention_base_cast (k j : ℕ) :
    (2*(((2*(j+1) : ℕ) : ℝ) + 2*((k:ℝ)+1))) =
      ((2*(2*(j+1)+2*(k+1)) : ℕ) : ℝ) := by
  push_cast
  ring

private theorem retention_base_le (k j : ℕ) :
    2*(2*(j+1)+2*(k+1)) ≤ 4*(k+2)*(j+1) := by
  have h1 : 4*j ≤ 4*(k+2)*j := Nat.mul_le_mul (by omega) le_rfl
  have h2 : 4*(k+2)*(j+1) = 4*(k+2)*j + 4*(k+2) := by ring
  omega

private theorem small_retention (k j : ℕ) :
    SKSharp.Sides.Small j (4*(k+2)*(2*k))
      (SKSharp.Heat.Sites.retention k (2*(j+1))) := by
  have hbase := retention_base_cast k j
  have hle := retention_base_le k j
  have hS := SKSharp.Sides.Small.of_nat (d := j) (A := 4*(k+2)) hle
  have hS' : ((2*(2*(j+1)+2*(k+1)) : ℕ) : ℝ) ≤ SKSharp.Sides.price j (4*(k+2)) :=
    hS.2
  have hn0 : (0:ℝ) ≤ ((2*(2*(j+1)+2*(k+1)) : ℕ) : ℝ) := by positivity
  unfold SKSharp.Heat.Sites.retention
  rw [hbase]
  refine ⟨pow_nonneg hn0 _, ?_⟩
  refine (pow_le_pow_left₀ hn0 hS' (2*k)).trans_eq ?_
  unfold SKSharp.Sides.price
  rw [← pow_mul]
  congr 1
  ring

public theorem GrowthRetention : SKSharp.ErrGrowthRetentionStatement := by
  unfold SKSharp.ErrGrowthRetentionStatement
  intro k j
  exact small_retention k j

end SKSharp.Errors.Proofs
