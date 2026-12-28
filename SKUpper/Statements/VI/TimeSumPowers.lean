module
public import SKUpper.Definitions.Local.VI.TimeSum

@[expose] public section
noncomputable section

open Set
open scoped BigOperators

namespace SKUpper

def IndividualAllowanceSumExactDoublingStepsStatement : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
    (∀ j ∈ doublingNodes a b,
      let step := doublingStep a b j
      a ≤ step.1 ∧ step.1 < step.2 ∧ step.2 ≤ b ∧ step.2 - step.1 ≤ step.1) ∧
    ((doublingNodes a b).card : ℝ) ≤ 1 + Real.logb 2 (b/a) ∧
    (∀ g : ℝ → ℝ,
      (∑ j ∈ doublingNodes a b, (g (doublingStep a b j).2 - g (doublingStep a b j).1)) =
        g b - g a) ∧
    (∀ p : ℝ, 0 < p →
      (∑ j ∈ doublingNodes a b, ((doublingStep a b j).1) ^ p) ≤
        b ^ p / (1 - (2 : ℝ) ^ (-p))) ∧
    (∑ j ∈ doublingNodes a b, a / (doublingStep a b j).1) ≤ 2

def IndividualAllowanceSumFourWindowPowerLedgerStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ c : ℝ, 0 ≤ c →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let T4 := pressureBudget N
      let s := scheduledFloor N β
      let A := hardStart N
      let R := middleStart N 1
      let F := stableStart N
      timeSumJoins N β ∧
      (N : ℝ)⁻¹ ≤ T4 ∧
      timeSumShellPrice N β c ≤ C * T4 ∧
      (∑ j ∈ doublingNodes A R,
        (doublingStep A R j).1 * hardRadius N (doublingStep A R j).1 ^ 2) ≤
        4*T4 + 4*R*rampWeight N ^ 2 ∧
      R * rampWeight N ^ 2 ≤ C * T4 ∧
      (∑ j ∈ doublingNodes R F, (doublingStep R F j).1 * rampWeight N ^ 2) ≤
        2 * F * rampWeight N ^ 2 ∧
      F * rampWeight N ^ 2 ≤ C * T4 ∧
      1 / ((N : ℝ) * s) ≤ C*T4 ∧
      (∀ t ∈ Icc F 1,
        1 / ((N : ℝ) * t) ≤ C*T4 ∧ 1 / ((N : ℝ) * t ^ (6/5 : ℝ)) ≤ C*T4) ∧
      scheduledTilt N ^ 5 = T4

end SKUpper
