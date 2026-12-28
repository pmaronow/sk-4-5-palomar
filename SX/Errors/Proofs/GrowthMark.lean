module
public import SX.Errors.Statements.Growth

namespace SKSharp.Errors.Proofs

private lemma growthMark_two_pow_mono (i k : ℕ) (h : i ≤ k) :
    (2 : ℝ) ^ ((i + 1) ^ 2) ≤ (2 : ℝ) ^ ((k + 1) ^ 2) :=
  pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega : i + 1 ≤ k + 1) 2)

private lemma growthMark_restore_pow_le (m : ℕ) (Q : SKSharp.Heat.CompactRow m) (i k : ℕ)
    (h : i ≤ k) :
    (SKSharp.Heat.Sites.restoreRate Q) ^ i ≤ (1 + 2 * Q.beta ^ 2) ^ k := by
  have hR0 : (0 : ℝ) ≤ SKSharp.Heat.Sites.restoreRate Q :=
    zero_le_one.trans (SKSharp.Heat.Sites.restoreRate_ge Q)
  have hR2 : SKSharp.Heat.Sites.restoreRate Q ≤ 1 + 2 * Q.beta ^ 2 := by
    show 1 + 2 * Q.scalarRate ≤ 1 + 2 * Q.beta ^ 2
    linarith [SKSharp.Heat.Sites.scalarRate_le Q]
  have hB : (1 : ℝ) ≤ 1 + 2 * Q.beta ^ 2 := by
    have := sq_nonneg Q.beta
    linarith
  calc (SKSharp.Heat.Sites.restoreRate Q) ^ i
      ≤ (1 + 2 * Q.beta ^ 2) ^ i := pow_le_pow_left₀ hR0 hR2 i
    _ ≤ (1 + 2 * Q.beta ^ 2) ^ k := pow_le_pow_right₀ hB h

public theorem GrowthMark : SKSharp.ErrGrowthMarkStatement := by
  unfold SKSharp.ErrGrowthMarkStatement
  intro m Q k i hik E hE
  have hML : 0 ≤ SKSharp.Heat.Sites.markedLoss Q i :=
    SKSharp.Heat.Sites.markedLoss_nonneg Q i
  have hA0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((i + 1) ^ 2) := by positivity
  have hAk0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((k + 1) ^ 2) := by positivity
  have hlo : 0 ≤ (2 : ℝ) ^ ((i + 1) ^ 2) * (SKSharp.Heat.Sites.markedLoss Q i * E) :=
    mul_nonneg hA0 (mul_nonneg hML hE)
  have hb : (1 : ℝ) + (i : ℝ) ≤ 1 + (k : ℝ) := by
    have : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
    linarith
  have hb0 : (0 : ℝ) ≤ 1 + (i : ℝ) := by positivity
  have hB0 : (0 : ℝ) ≤ 1 + (k : ℝ) := by positivity
  have hc := growthMark_restore_pow_le m Q i k hik
  have hA := growthMark_two_pow_mono i k hik
  have hR0 : (0 : ℝ) ≤ SKSharp.Heat.Sites.restoreRate Q ^ i :=
    pow_nonneg (zero_le_one.trans (SKSharp.Heat.Sites.restoreRate_ge Q)) i
  have hcore : (2 : ℝ) ^ ((i + 1) ^ 2) * ((1 + (i : ℝ)) * SKSharp.Heat.Sites.restoreRate Q ^ i)
      ≤ (2 : ℝ) ^ ((k + 1) ^ 2) * ((1 + (k : ℝ)) * (1 + 2 * Q.beta ^ 2) ^ k) :=
    mul_le_mul hA (mul_le_mul hb hc hR0 hB0) (mul_nonneg hb0 hR0) hAk0
  have key : (2 : ℝ) ^ ((i + 1) ^ 2) * SKSharp.Heat.Sites.markedLoss Q i
      ≤ SKSharp.errGrowthMarks Q.beta k := by
    unfold SKSharp.Heat.Sites.markedLoss SKSharp.errGrowthMarks
    exact hcore
  have hup : (2 : ℝ) ^ ((i + 1) ^ 2) * (SKSharp.Heat.Sites.markedLoss Q i * E)
      ≤ SKSharp.errGrowthMarks Q.beta k * E := by
    calc (2 : ℝ) ^ ((i + 1) ^ 2) * (SKSharp.Heat.Sites.markedLoss Q i * E)
        = ((2 : ℝ) ^ ((i + 1) ^ 2) * SKSharp.Heat.Sites.markedLoss Q i) * E := by ring
      _ ≤ SKSharp.errGrowthMarks Q.beta k * E := mul_le_mul_of_nonneg_right key hE
  rw [Set.mem_Icc]
  exact ⟨hlo, hup⟩

end SKSharp.Errors.Proofs
