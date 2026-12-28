module
public import SKUpper.Definitions.Profile

@[expose] public section
noncomputable section

open Set
open scoped BigOperators

namespace SKUpper

def timeSumJoins (N : ℕ) (β : ℝ) : Prop :=
  0 < firstTime N β ∧ firstTime N β < hardStart N ∧
    hardStart N < middleStart N 1 ∧ middleStart N 1 < stableStart N ∧ stableStart N < 1

def timeSumMinimum (N : ℕ) (β : ℝ) (t : ℝ) :=
  fieldMinimum N β t (scheduledFloor N β)

def timeSumStepGain (N : ℕ) (β a b : ℝ) (j : ℕ) :=
  let step := doublingStep a b j
  timeSumMinimum N β step.2 - timeSumMinimum N β step.1

def timeSumShellPrice (N : ℕ) (β c : ℝ) :=
  let s := scheduledFloor N β
  let A := hardStart N
  logSize N ^ (c + 1) / ((N : ℝ) * s) +
    (N : ℝ) ^ (-(2 : ℝ)) * A +
    (N : ℝ) ^ (-(2/3 : ℝ)) * A ^ (1/3 : ℝ) +
    (N : ℝ) ^ (-(10/13 : ℝ)) * s ^ (-(5/13 : ℝ)) * A ^ (3/13 : ℝ)

def AtTimeSumNode (N : ℕ) (β t : ℝ) (D : Trial) : Prop :=
  D.N = N ∧ D.β = β ∧ D.ρ = t ∧ D.s = scheduledFloor N β

end SKUpper
