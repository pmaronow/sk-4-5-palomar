module
public import SKUpper.Definitions.Scales

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

structure LedgerPoint where
  z : ℝ
  c_v : ℝ
  band : c_v ∈ Icc (0:ℝ) (4/25)

def fieldExponent (p : LedgerPoint) := (2/5:ℝ)-p.z

def HardLedger (p : LedgerPoint) : Prop := p.z ∈ Icc (0:ℝ) (1/15)

def MiddleLedger (p : LedgerPoint) : Prop := p.z ∈ Icc (1/15:ℝ) (7/30)

def farMargins (p : LedgerPoint) : List ℝ := [
  4/45-p.c_v/3-5*p.z/27, 2/15-5*p.c_v/9-p.z/9,
  34/225-7*p.c_v/9-11*p.z/135, 2/15-4*p.c_v/9-p.z/3,
  24/175-5*p.c_v/7-11*p.z/105]

def ScaleIdentitiesStatement : Prop := ∀ (N : ℕ) (β ρ : ℝ), 0 < N → 1 < β → 0 < ρ →
  let T := endpointWidth N
  let u := bandScale N ρ
  let M := clockMass N β ρ
  M⁻¹ = 4*β⁻¹^2*T^3*u ∧
  baseDefect N β ρ = (4/β^2)^(2/3:ℝ)*T^2*u^(2/3:ℝ) ∧
  varianceBudget N β ρ = (4/β^2)^(2/3:ℝ)*T^2*u ∧
  ρ*varianceBudget N β ρ = (4:ℝ)^(-(1/3:ℝ))*β^(-(4/3:ℝ))*pressureBudget N ∧
  signedBudget N β ρ = 4*β⁻¹^2*pressureBudget N ∧
  ρ/(M*T) = β⁻¹^2*pressureBudget N ∧ scheduledTilt N^5 = pressureBudget N

def StandingSizeStatement : Prop := ∀ (β : ℝ) (K : Constants β), 1 < β →
  ∃ N₀ : ℕ, ∀ N ≥ N₀, Standing K N

end SKUpper
