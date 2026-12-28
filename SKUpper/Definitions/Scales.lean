module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

structure Constants (β : ℝ) where
  tiltLimit : ℝ
  scalarCost : ℝ
  cutoff : ℝ
  far : ℝ
  rootFactor : ℝ
  reserveFraction : ℝ
  guardFraction : ℝ
  lagFraction : ℝ
  middleFraction : ℝ
  defectFactor : ℝ
  regularFactor : ℝ
  tiltRange : 0 < tiltLimit ∧ tiltLimit ≤ β/4
  positive : 0 < scalarCost ∧ 0 < cutoff ∧ 0 < far ∧ 0 < rootFactor ∧ 0 < reserveFraction ∧
    0 < guardFraction ∧ 0 < lagFraction ∧ 0 < middleFraction ∧
    0 < defectFactor ∧ 0 < regularFactor

def logSize (N : ℕ) : ℝ := 1 + Real.log (2 + (N : ℝ))

def endpointWidth (N : ℕ) : ℝ := (N : ℝ) ^ (-(1/5 : ℝ))

def scheduledTilt (N : ℕ) : ℝ := (N : ℝ) ^ (-(4/25 : ℝ))

def scheduledFloor (N : ℕ) (β : ℝ) := scheduledTilt N / β

def firstTime (N : ℕ) (β : ℝ) := ((N : ℝ)*β^2)⁻¹

def hardStart (N : ℕ) := (endpointWidth N)^2

def middleStart (N : ℕ) (cutoff : ℝ) := cutoff * (N : ℝ) ^ (-(1/3 : ℝ))

def stableStart (N : ℕ) := (N : ℝ) ^ (-(1/6 : ℝ))

def fieldSpeed (β ρ : ℝ) := β^2 * ρ

def clockMass (N : ℕ) (β ρ : ℝ) := (N : ℝ) * fieldSpeed β ρ

def bandScale (N : ℕ) (ρ : ℝ) := hardStart N / (4*ρ)

def bottomWidth (N : ℕ) (ρ : ℝ) := endpointWidth N / bandScale N ρ

def centerSlopeDenom (N : ℕ) (ρ : ℝ) := ρ / hardStart N

def rampWeight (N : ℕ) : ℝ := (N : ℝ) ^ (-(3 : ℝ))

def hardRadius (N : ℕ) (ρ : ℝ) := 4 * endpointWidth N * bandScale N ρ + rampWeight N

def baseDefect (N : ℕ) (β ρ : ℝ) := clockMass N β ρ ^ (-(2/3 : ℝ))

def varianceBudget (N : ℕ) (β ρ : ℝ) := baseDefect N β ρ * bandScale N ρ ^ (1/3 : ℝ)

def signedBudget (N : ℕ) (β ρ : ℝ) := bottomWidth N ρ / clockMass N β ρ

def pressureBudget (N : ℕ) := (endpointWidth N)^4

def Standing {β : ℝ} (K : Constants β) (N : ℕ) : Prop :=
  2 ≤ N ∧ 0 < firstTime N β ∧ firstTime N β < hardStart N ∧
  hardStart N < middleStart N K.cutoff ∧ middleStart N K.cutoff < stableStart N ∧
  stableStart N ≤ 1/2 ∧ scheduledTilt N ≤ K.tiltLimit ∧
  0 < scheduledFloor N β ∧ scheduledFloor N β ≤ 1/2 ∧
  1 ≤ β^2 * (N : ℝ)^(3/5 : ℝ) / 2 ∧
  (N : ℝ)^(-(6/5 : ℝ)) ≤ (N : ℝ)⁻¹ ∧ (N : ℝ)⁻¹ ≤ scheduledFloor N β

def doublingNodes (a b : ℝ) : Finset ℕ :=
  (Finset.range (⌈Real.logb 2 (b/a)⌉₊ + 1)).filter (fun j => (2:ℝ)^j*a < b)

def doublingStep (a b : ℝ) (j : ℕ) : ℝ × ℝ :=
  ((2:ℝ)^j*a, min ((2:ℝ)^(j+1)*a) b)

def timePartition {β : ℝ} (K : Constants β) (N : ℕ) : Set (ℝ × ℝ) :=
  {(0, firstTime N β)} ∪ ⋃ ab ∈
    ({(firstTime N β, hardStart N), (hardStart N, middleStart N K.cutoff),
      (middleStart N K.cutoff, stableStart N), (stableStart N, 1)} : Set (ℝ × ℝ)),
    doublingStep ab.1 ab.2 '' (doublingNodes ab.1 ab.2 : Set ℕ)

def exteriorDepth (N : ℕ) (precision : ℝ) : ℕ := ⌈precision * Real.logb 2 N⌉₊

def rootDepth (H C v : ℝ) : ℕ := ⌈Real.logb 2 (C*v/H)⌉₊

def flankMass (c U u v : ℝ) := c*U*u/v

def guardWidth (c U u v : ℝ) := c*U*Real.sqrt (u/v)

def sweepLag (c v u : ℝ) (j : ℕ) := c*Real.sqrt (v*u)/(2:ℝ)^j

def lastLagIndex (c v u D₀ ℓ : ℝ) : ℕ :=
  ⌈Real.logb 2 (sweepLag c v u 0 / Real.exp (-4*D₀*ℓ))⌉₊

def reserveCount (v H : ℝ) := max 1 (v/H)

def reserveMass (c u v H : ℝ) := c*u/reserveCount v H

def widthExponent (N : ℕ) (U H : ℝ) := Real.logb N (U/H)

def HardGeometryScaleDomain {β : ℝ} (K : Constants β) (N : ℕ) (ρ : ℝ) : Prop :=
  2*K.lagFraction < K.guardFraction*K.rootFactor ∧
  bottomWidth N ρ < min 1 K.rootFactor * bandScale N ρ

def HardRootThresholdStatement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
    2*K.lagFraction < K.guardFraction*K.rootFactor →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ρ ∈ Icc (hardStart N) (middleStart N K.cutoff),
      HardGeometryScaleDomain K N ρ

end SKUpper
