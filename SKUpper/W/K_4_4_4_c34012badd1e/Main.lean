module
public import SKUpper.Statements.I.MiddleTrialConstruction

public section
open scoped BigOperators

private theorem geomRange_le (a : ℝ) (ha : 0 ≤ a) :
    ∀ n : ℕ, (∑ j ∈ Finset.range n, (2 : ℝ)^j * a) ≤ (2 : ℝ)^n * a := by
  intro n
  induction n with
  | zero => simpa using ha
  | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        (∑ j ∈ Finset.range n, (2 : ℝ)^j * a) + (2 : ℝ)^n * a ≤
            (2 : ℝ)^n * a + (2 : ℝ)^n * a := add_le_add_left ih _
        _ = (2 : ℝ)^(n + 1) * a := by rw [pow_succ]; ring

private theorem filteredGeom_le_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ n : ℕ,
      (∑ j ∈ (Finset.range n).filter (fun j => (2 : ℝ)^j * a < b),
        (2 : ℝ)^j * a) ≤ 2 * b := by
  intro n
  induction n with
  | zero => simp [hb]
  | succ n ih =>
      by_cases hn : (2 : ℝ)^n * a < b
      · have heq :
            (Finset.range (n + 1)).filter (fun j => (2 : ℝ)^j * a < b) =
              insert n ((Finset.range n).filter (fun j => (2 : ℝ)^j * a < b)) := by
          rw [Finset.range_add_one, Finset.filter_insert]
          simp [hn]
        have hnot : n ∉ (Finset.range n).filter (fun j => (2 : ℝ)^j * a < b) := by
          simp
        rw [heq, Finset.sum_insert hnot]
        have hprefix :
            (∑ j ∈ (Finset.range n).filter (fun j => (2 : ℝ)^j * a < b),
              (2 : ℝ)^j * a) ≤ (2 : ℝ)^n * a := by
          calc
            (∑ j ∈ (Finset.range n).filter (fun j => (2 : ℝ)^j * a < b),
                (2 : ℝ)^j * a) ≤ ∑ j ∈ Finset.range n, (2 : ℝ)^j * a := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  intro j hj₁ hj₂
                  exact mul_nonneg (by positivity) ha
            _ ≤ (2 : ℝ)^n * a := geomRange_le a ha n
        nlinarith
      · have heq :
            (Finset.range (n + 1)).filter (fun j => (2 : ℝ)^j * a < b) =
              (Finset.range n).filter (fun j => (2 : ℝ)^j * a < b) := by
          rw [Finset.range_add_one, Finset.filter_insert]
          simp [hn]
        simpa [heq] using ih

public theorem SKUpper.W.K_4_4_4_c34012badd1e.main :
    SKUpper.MiddleNodeAllowanceStatement := by
  intro β K N hS
  have hN : 0 < N := by
    have := hS.1
    omega
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hpow : 0 < (N : ℝ)^(-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hNreal _
  have hcut : 0 < K.cutoff := K.positive.2.1
  have ha : 0 ≤ SKUpper.middleStart N K.cutoff := by
    unfold SKUpper.middleStart
    exact mul_nonneg (le_of_lt hcut) (le_of_lt hpow)
  have hab : SKUpper.middleStart N K.cutoff < SKUpper.stableStart N := hS.2.2.2.2.1
  let a := SKUpper.middleStart N K.cutoff
  let b := SKUpper.stableStart N
  let w := SKUpper.rampWeight N
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hsum :
      (∑ j ∈ SKUpper.doublingNodes a b, (2 : ℝ)^j * a) ≤ 2 * b := by
    simpa [a, b, SKUpper.doublingNodes] using
      (filteredGeom_le_two a b ha hb
        (⌈Real.logb 2 (b / a)⌉₊ + 1))
  have hscaled := mul_le_mul_of_nonneg_right hsum (sq_nonneg w)
  simpa [Finset.sum_mul, a, b, w, SKUpper.doublingStep] using hscaled
