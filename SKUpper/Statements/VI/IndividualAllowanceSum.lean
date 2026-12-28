module
public import SKUpper.Definitions.Local.VI.TimeSum
public import SKUpper.Statements.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SKUpper

def TimeSumFiniteModelStatement : Prop :=
  ∀ (β : ℝ), 1 < β → ∀ N : ℕ, 2 ≤ N →
    Integrable (SKMeanBias.logPartition N β) (SKMeanBias.couplingLaw N) ∧
    (∀ g : SKMeanBias.Couplings N,
      |SKMeanBias.logPartition N β g - (N : ℝ) * Real.log 2| ≤
        β / Real.sqrt (N : ℝ) * ∑ e : SKMeanBias.Edge N, |g e|) ∧
    SKMeanBias.pressure N β = QuantitativePaper.pressure N β ∧
    SKMeanBias.parisiLimit β = Paper.parisiPDEValue β 0

def InitialAndShellTimeSum (N : ℕ) (β C c : ℝ) : Prop :=
  let t₀ := firstTime N β
  let A := hardStart N
  timeSumMinimum N β t₀ - timeSumMinimum N β 0 ≤ (N : ℝ)⁻¹ ∧
  (∀ j ∈ doublingNodes t₀ A,
    let step := doublingStep t₀ A j
    ∃ D : Trial, AtTimeSumNode N β step.1 D ∧ Ordinary D ∧
      timeSumStepGain N β t₀ A j ≤ (β^2/4) * (step.2 - step.1) * defect D) ∧
  timeSumMinimum N β A - timeSumMinimum N β t₀ ≤ C * timeSumShellPrice N β c ∧
  C * timeSumShellPrice N β c ≤ C^2 * pressureBudget N

def HardTimeSum (N : ℕ) (β C : ℝ) (b : ℕ → ℝ) : Prop :=
  (∀ j ∈ hardIndices N, 0 ≤ b j ∧
    timeSumStepGain N β (hardStart N) (middleStart N 1) j ≤
      β^2/4 * b j + β^2/4 * hardTime N j * hardRadius N (hardTime N j)^2) ∧
  (∑ j ∈ hardIndices N, β^2/4 * hardTime N j * hardRadius N (hardTime N j)^2) ≤
    C * pressureBudget N

def MiddleAndStableTimeSum (N : ℕ) (β C : ℝ) : Prop :=
  let R := middleStart N 1
  let F := stableStart N
  let cost := C * logSize N^C * pressureBudget N
  (∀ j ∈ doublingNodes R F,
    let step := doublingStep R F j
    ∃ D : Trial, AtTimeSumNode N β step.1 D ∧ MiddleTrial D ∧
      step.1 * defect D ≤ cost ∧
      timeSumStepGain N β R F j ≤ β^2/4 * (step.2-step.1) * defect D +
        β^2/4 * step.1 * rampWeight N^2) ∧
  (∑ j ∈ doublingNodes R F, β^2/4 * (doublingStep R F j).1 * rampWeight N^2) ≤
    C * F * rampWeight N^2 ∧
  (∀ j ∈ doublingNodes F 1,
    let step := doublingStep F 1 j
    ∃ D : Trial, AtTimeSumNode N β step.1 D ∧ Ordinary D ∧
      step.1 * defect D ≤ cost ∧
      timeSumStepGain N β F 1 j ≤ β^2/4 * (step.2-step.1) * defect D)

def IndividualAllowanceSumStatement : Prop :=
  TimeSumFiniteModelStatement ∧
  ∀ β : ℝ, 1 < β → ∃ tilt₀ Cs C c : ℝ,
    ScalarClipping β tilt₀ Cs ∧ 0 < C ∧ 0 ≤ c ∧
    (∀ N : ℕ, 2 ≤ N → 0 ≤ SKMeanBias.finiteBias N β) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      2 ≤ N ∧ timeSumJoins N β ∧ scheduledTilt N ≤ tilt₀ ∧
      Nonempty (HardChoice N β) ∧
      ((hardIndices N).card : ℝ) ≤ C * logSize N ∧
      InitialAndShellTimeSum N β C c ∧ MiddleAndStableTimeSum N β C ∧
      (∀ (D : HardChoice N β) (b : ℕ → ℝ), SuppliedAllowances N β D b →
        HardTimeSum N β C b ∧
        0 ≤ endpointGap N β ∧
        endpointGap N β ≤ C * logSize N ^ C * pressureBudget N +
          C * ∑ j ∈ hardIndices N, b j) ∧
      SKMeanBias.finiteBias N β ≤ 2 * endpointGap N β + 32 * β * Cs * scheduledTilt N^5

end SKUpper
