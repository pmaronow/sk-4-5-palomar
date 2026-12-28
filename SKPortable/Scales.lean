module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

noncomputable section

namespace SKPortable

def logSize (N : ℕ) : ℝ := 1 + Real.log (2 + (N : ℝ))

def endpointWidth (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 5 : ℝ))

def scheduledTilt (N : ℕ) : ℝ := (N : ℝ) ^ (-(4 / 25 : ℝ))

def scheduledFloor (N : ℕ) (β : ℝ) : ℝ := scheduledTilt N / β

def firstTime (N : ℕ) (β : ℝ) : ℝ := ((N : ℝ) * β ^ 2)⁻¹

def hardStart (N : ℕ) : ℝ := (endpointWidth N) ^ 2

def middleStart (N : ℕ) (cutoff : ℝ) : ℝ := cutoff * (N : ℝ) ^ (-(1 / 3 : ℝ))

def stableStart (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 6 : ℝ))

def clockMass (N : ℕ) (β t : ℝ) : ℝ := (N : ℝ) * (β ^ 2 * t)

def bandScale (N : ℕ) (t : ℝ) : ℝ := hardStart N / (4 * t)

def bottomWidth (N : ℕ) (t : ℝ) : ℝ := endpointWidth N / bandScale N t

def rampWeight (N : ℕ) : ℝ := (N : ℝ) ^ (-(3 : ℝ))

def hardRadius (N : ℕ) (t : ℝ) : ℝ := 4 * endpointWidth N * bandScale N t + rampWeight N

def baseDefect (N : ℕ) (β t : ℝ) : ℝ := clockMass N β t ^ (-(2 / 3 : ℝ))

def varianceBudget (N : ℕ) (β t : ℝ) : ℝ :=
  baseDefect N β t * bandScale N t ^ (1 / 3 : ℝ)

def signedBudget (N : ℕ) (β t : ℝ) : ℝ := bottomWidth N t / clockMass N β t

def pressureBudget (N : ℕ) : ℝ := (endpointWidth N) ^ 4

def Standing (β cutoff tiltLimit : ℝ) (N : ℕ) : Prop :=
  2 ≤ N ∧ 0 < firstTime N β ∧ firstTime N β < hardStart N ∧
  hardStart N < middleStart N cutoff ∧ middleStart N cutoff < stableStart N ∧
  stableStart N ≤ 1 / 2 ∧ scheduledTilt N ≤ tiltLimit ∧
  0 < scheduledFloor N β ∧ scheduledFloor N β ≤ 1 / 2 ∧
  2 * scheduledFloor N β ≤ 1 / 2 ∧
  1 ≤ β ^ 2 * (N : ℝ) ^ (3 / 5 : ℝ) / 2 ∧
  (N : ℝ) ^ (-(6 / 5 : ℝ)) ≤ (N : ℝ)⁻¹ ∧ (N : ℝ)⁻¹ ≤ scheduledFloor N β

def StandingSizeStatement : Prop :=
  ∀ (β cutoff tiltLimit : ℝ), 1 < β → 0 < cutoff → 0 < tiltLimit →
    tiltLimit ≤ β / 4 → ∃ N₀ : ℕ, ∀ N ≥ N₀, Standing β cutoff tiltLimit N

def StandingFloorSeparationStatement : Prop :=
  ∀ (β bound : ℝ), 0 < β → 0 < bound →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N ∧ bound * endpointWidth N ≤ scheduledFloor N β

def HalfTimeClockStatement : Prop :=
  ∀ (N : ℕ) (β t : ℝ), 0 < N → 0 < β → hardStart N ≤ t →
    1 ≤ β ^ 2 * (N : ℝ) ^ (3 / 5 : ℝ) / 2 →
    1 ≤ clockMass N β (t / 2) ∧
    clockMass N β (t / 2) = clockMass N β t / 2 ∧
    bandScale N (t / 2) = 2 * bandScale N t

def ScaleMassIdentitiesStatement : Prop :=
  ∀ (N : ℕ) (β t : ℝ), 0 < N → 0 < β → 0 < t →
    let T := endpointWidth N
    let u := bandScale N t
    let M := clockMass N β t
    M⁻¹ = 4 * (β⁻¹) ^ 2 * T ^ 3 * u ∧
    baseDefect N β t = (4 / β ^ 2) ^ (2 / 3 : ℝ) * T ^ 2 * u ^ (2 / 3 : ℝ) ∧
    varianceBudget N β t = (4 / β ^ 2) ^ (2 / 3 : ℝ) * T ^ 2 * u

def ScaleBudgetIdentitiesStatement : Prop :=
  ∀ (N : ℕ) (β t : ℝ), 0 < N → 0 < β → 0 < t →
    let T := endpointWidth N
    let M := clockMass N β t
    let P := pressureBudget N
    t * varianceBudget N β t = (4 : ℝ) ^ (-(1 / 3 : ℝ)) * β ^ (-(4 / 3 : ℝ)) * P ∧
    signedBudget N β t = 4 * (β⁻¹) ^ 2 * P ∧
    t / (M * T) = (β⁻¹) ^ 2 * P ∧
    β ^ 2 * firstTime N β = (N : ℝ)⁻¹

def ScaleTiltIdentitiesStatement : Prop :=
  ∀ (N : ℕ) (β : ℝ), 0 < N → 0 < β →
    scheduledTilt N ^ 5 = pressureBudget N ∧
    scheduledFloor N β ^ 5 = (β⁻¹) ^ 5 * pressureBudget N ∧
    pressureBudget N = (N : ℝ) ^ (-(4 / 5 : ℝ))

def ScaleIdentitiesStatement : Prop :=
  ScaleMassIdentitiesStatement ∧ ScaleBudgetIdentitiesStatement ∧ ScaleTiltIdentitiesStatement

def HardRootThresholdStatement : Prop :=
  ∀ (cutoff rootFactor : ℝ), 0 < cutoff → 0 < rootFactor →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N ∧
      ∀ t ∈ Set.Icc (hardStart N) (middleStart N cutoff),
        bottomWidth N t / bandScale N t ≤
          16 * cutoff ^ 2 * (N : ℝ) ^ (-(1 / 15 : ℝ)) ∧
        bottomWidth N t < min 1 rootFactor * bandScale N t

def DyadicRootWidthStatement : Prop :=
  ∀ (H target : ℝ), 0 < H → 0 < target →
    let k := ⌈Real.logb 2 (target / H)⌉₊
    target ≤ (2 : ℝ) ^ k * H ∧
    (∀ j : ℕ, j < k → (2 : ℝ) ^ j * H < target) ∧
    (2 : ℝ) ^ k * H ≤ max H (2 * target)

def ExteriorPrecisionStatement : Prop :=
  ∀ (N : ℕ) (Kext : ℝ), 2 ≤ N → 0 ≤ Kext →
    let depth := ⌈Kext * Real.logb 2 (N : ℝ)⌉₊
    ((2 : ℝ) ^ depth)⁻¹ ≤ (N : ℝ) ^ (-Kext)

def LogPowerDecayStatement : Prop :=
  ∀ (d margin tolerance : ℝ), 0 ≤ d → 0 < margin → 0 < tolerance →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N ∧
      (logSize N) ^ d * (N : ℝ) ^ (-margin) ≤ tolerance

def PublicLogComparisonStatement : Prop :=
  ∀ N : ℕ, 2 ≤ N → 1 ≤ logSize N ∧
    logSize N ≤ (1 + Real.log 2) * (1 + Real.log (N : ℝ))

end SKPortable
