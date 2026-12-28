module
public import SX.Errors.Statements.Growth

namespace SKSharp.Errors.Proofs

private theorem growth_term_le (F E A : ℝ) (i : ℕ) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hA : A ≤ F * E) :
    A / (Nat.factorial i : ℝ) ≤ F * E := by
  have h1 : 1 ≤ Nat.factorial i := Nat.factorial_pos i
  have hfac : (1 : ℝ) ≤ (Nat.factorial i : ℝ) := by exact_mod_cast h1
  have hFE : 0 ≤ F * E := mul_nonneg hF hE
  have hpos : (0 : ℝ) ≤ (Nat.factorial i : ℝ) := by linarith
  calc A / (Nat.factorial i : ℝ) ≤ (F * E) / (Nat.factorial i : ℝ) :=
        div_le_div_of_nonneg_right hA hpos
    _ ≤ F * E := div_le_self hFE hfac

public theorem GrowthSum : SKSharp.ErrGrowthSumStatement := by
  intro m Q ν k z F E hF hE hA
  unfold SKSharp.Heat.Sites.siteBudget
  have hsum :
      ∑ j ∈ Finset.range (k+1), SKSharp.Heat.Sites.siteAllowance Q ν j z E / (Nat.factorial j : ℝ)
        ≤ ∑ j ∈ Finset.range (k+1), F * E :=
    Finset.sum_le_sum (fun j hj =>
      growth_term_le F E _ j hF hE (hA j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  push_cast at hsum
  have hexp : (1 + ((k : ℝ) + 1) * F) * E = E + ((k : ℝ) + 1) * (F * E) := by ring
  rw [hexp]
  linarith

end SKSharp.Errors.Proofs
