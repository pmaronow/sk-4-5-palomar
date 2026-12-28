module
public import SKUpper.Statements.VI.IndividualAllowanceSum
public import SKUpper.Statements.VI.TimeSumPowers

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace SKUpper

def IndividualAllowanceSumShellReceiptsStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, InitialAndShellTimeSum N β C c

def IndividualAllowanceSumHardStepReceiptsStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    Nonempty (HardChoice N β) ∧
    ∀ (D : HardChoice N β) (b : ℕ → ℝ), SuppliedAllowances N β D b →
      HardTimeSum N β C b

def IndividualAllowanceSumMiddleStableReceiptsStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, MiddleAndStableTimeSum N β C

def IndividualAllowanceSumIndividualHardReceiptsStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    2 ≤ N ∧ timeSumJoins N β ∧ Nonempty (HardChoice N β) ∧
    ((hardIndices N).card : ℝ) ≤ C * logSize N ∧
    InitialAndShellTimeSum N β C c ∧ MiddleAndStableTimeSum N β C ∧
    ∀ (D : HardChoice N β) (b : ℕ → ℝ), SuppliedAllowances N β D b →
      HardTimeSum N β C b ∧
      endpointGap N β ≤ C * logSize N^C * pressureBudget N +
        C * ∑ j ∈ hardIndices N, b j

def IndividualAllowanceSumCountingPressureAdapterStatement : Prop :=
  TimeSumFiniteModelStatement ∧
  ∀ β : ℝ, 1 < β → ∃ tilt₀ Cs : ℝ, ScalarClipping β tilt₀ Cs ∧
    (∀ N : ℕ, 2 ≤ N → 0 ≤ SKMeanBias.finiteBias N β) ∧
    (∀ N : ℕ, 2 ≤ N →
      let s := scheduledFloor N β
      completedMoment N β s = QuantitativePaper.pressure N β +
        QuantitativePaper.centeredCGF N β s / ((N : ℝ) * s) + β^2*s/(4*(N : ℝ))) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      scheduledTilt N ≤ tilt₀ ∧ 0 ≤ endpointGap N β ∧
      SKMeanBias.finiteBias N β ≤ 2 * endpointGap N β + 32*β*Cs*scheduledTilt N^5

end SKUpper
