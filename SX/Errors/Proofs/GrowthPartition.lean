module
public import SX.Errors.Statements.Growth

namespace SKSharp.Errors.Proofs

private theorem arg_le (β d t s : ℝ) (hd : d ≤ β^2) (ht : 1 ≤ t) (hs : 0 ≤ s) :
    d * (2*(2*t+2*(s+1)+2))^2 ≤ t^2 * (β^2*(4*(s+3))^2) := by
  have hA0 : 0 ≤ 2*(2*t+2*(s+1)+2) := by linarith
  have hAle : 2*(2*t+2*(s+1)+2) ≤ 4*(s+3)*t := by
    nlinarith [mul_nonneg hs (sub_nonneg.2 ht)]
  have h1 : d * (2*(2*t+2*(s+1)+2))^2 ≤ β^2 * (2*(2*t+2*(s+1)+2))^2 :=
    mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  have h2 : (2*(2*t+2*(s+1)+2))^2 ≤ (4*(s+3)*t)^2 := pow_le_pow_left₀ hA0 hAle 2
  have h3 : β^2 * (2*(2*t+2*(s+1)+2))^2 ≤ β^2 * (4*(s+3)*t)^2 :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
  have h4 : β^2 * (4*(s+3)*t)^2 = t^2 * (β^2*(4*(s+3))^2) := by ring
  exact h1.trans (h3.trans h4.le)

private theorem exp_arg_le (β d : ℝ) (hd : d ≤ β^2) (j k : ℕ) :
    d * (2*((((2*(j+1)+2*(k+1)) : ℕ) : ℝ)+2))^2 ≤
      (((j+1)^2 : ℕ) : ℝ) * (β^2*(4*((k:ℝ)+3))^2) := by
  have e1 : (((2*(j+1)+2*(k+1)) : ℕ) : ℝ) = 2*((j:ℝ)+1)+2*((k:ℝ)+1) := by
    push_cast; ring
  have e2 : (((j+1)^2 : ℕ) : ℝ) = ((j:ℝ)+1)^2 := by
    push_cast; ring
  rw [e1, e2]
  exact arg_le β d ((j:ℝ)+1) (k:ℝ) hd (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    (Nat.cast_nonneg k)

private theorem loss_nonneg (d : ℝ) (j k : ℕ) :
    0 ≤ SKSharp.Heat.SKRow.Schedule.partitionLoss d (2*(j+1)+2*(k+1)) := by
  unfold SKSharp.Heat.SKRow.Schedule.partitionLoss
  exact (Real.exp_pos _).le

private theorem loss_le (β d : ℝ) (hd : d ≤ β^2) (k j : ℕ) :
    SKSharp.Heat.SKRow.Schedule.partitionLoss d (2*(j+1)+2*(k+1)) ≤
      SKSharp.Sides.price j ⌈SKSharp.errGrowthPartitionBase β k⌉₊ := by
  unfold SKSharp.Heat.SKRow.Schedule.partitionLoss SKSharp.errGrowthPartitionBase
    SKSharp.Sides.price
  have hexp := Real.exp_le_exp.mpr (exp_arg_le β d hd j k)
  rw [Real.exp_nat_mul] at hexp
  have hC : Real.exp (β^2 * (4*((k:ℝ)+3))^2) ≤
      (2:ℝ)^⌈Real.exp (β^2 * (4*((k:ℝ)+3))^2)⌉₊ :=
    (Nat.le_ceil _).trans (SKSharp.BudgetScale.nat_le_two_pow _)
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hC ((j+1)^2)
  rw [← pow_mul] at hpow
  exact hexp.trans hpow

public theorem GrowthPartition : SKSharp.ErrGrowthPartitionStatement := by
  intro β d hd k j
  unfold SKSharp.Sides.Small
  exact Set.mem_Icc.mpr ⟨loss_nonneg d j k, loss_le β d hd k j⟩

end SKSharp.Errors.Proofs
