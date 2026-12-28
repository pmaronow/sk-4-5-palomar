module
public import Solution
@[expose] public section
open Filter
open scoped Topology
namespace SKMeanBias

def FourFifthsStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    0 ≤ finiteBias n β ∧ finiteBias n β ≤
      C * (1 + Real.log (n : ℝ)) ^ C * (n : ℝ) ^ (-(4 / 5 : ℝ))

def SlackLowerStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      c * (n : ℝ) ^ (-(5 / 6 : ℝ) - ε) ≤ finiteBias n β

def TwoSidedStatement : Prop :=
  ∀ β : ℝ, 1 < β →
    Tendsto (fun n : ℕ => pressure n β) atTop (𝓝 (parisiLimit β)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → 0 ≤ finiteBias n β ∧
      finiteBias n β ≤ C * (1 + Real.log (n : ℝ)) ^ C * (n : ℝ) ^ (-(4 / 5 : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      c * (n : ℝ) ^ (-(5 / 6 : ℝ) - ε) ≤ finiteBias n β)

def FiniteGapFloorStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : ℕ, 0 < K →
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 0 < n → n ≤ K → a ≤ finiteBias n β

def AllSizeSlackLowerStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n : ℝ) ^ (-(5 / 6 : ℝ) - ε) ≤ finiteBias n β

def AllSizeTwoSidedStatement : Prop := FourFifthsStatement ∧ AllSizeSlackLowerStatement ∧
  ∀ β : ℝ, 1 < β → Tendsto (fun n : ℕ => pressure n β) atTop (𝓝 (parisiLimit β))

end SKMeanBias
