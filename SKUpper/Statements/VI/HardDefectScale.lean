module
public import SKUpper.Statements.Closure
public import SKUpper.Definitions.Powers

@[expose] public section
noncomputable section
open Set
namespace SKUpper

def HardPriceScalesOn (D : Trial) (C : ℝ) : Prop :=
  let N := D.N
  let M := clockMass N D.β D.ρ
  let T := endpointWidth N
  let u := bandScale N D.ρ
  let ε := rampWeight N
  let P := pressureBudget N
  0 ≤ hardPrice D ∧
  D.ρ * varianceBudget N D.β D.ρ = (4 : ℝ)^(-(1/3 : ℝ)) * D.β^(-(4/3 : ℝ)) * P ∧
  D.ρ / (M * T) = D.β⁻¹^2 * P ∧
  signedBudget N D.β D.ρ = 4 * D.β⁻¹^2 * P ∧
  D.ρ / (M * D.s) ≤ C * P * (N : ℝ)^(-(1/25 : ℝ)) ∧
  (N : ℝ)⁻¹ = P * (N : ℝ)^(-(1/5 : ℝ)) ∧
  D.ρ * (hardRadius N D.ρ)^2 / P = 4*u + 2*ε/T + D.ρ*ε^2/P ∧
  0 < u ∧ u ≤ 1/4 ∧
  2*ε/T ≤ C * (N : ℝ)^(-(14/5 : ℝ)) ∧
  D.ρ*ε^2/P ≤ C * (N : ℝ)^(-(83/15 : ℝ)) ∧
  hardPrice D ≤ C * logSize N^C * P

def HardDefectReportSixTermHardPriceStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ cutoff : ℝ, 0 < cutoff →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
      ∀ ρ ∈ Ico (hardStart N) (middleStart N cutoff),
        ∀ D : Trial, D.N = N → D.β = β → D.ρ = ρ → D.s = scheduledFloor N β →
          HardPriceScalesOn D C

end SKUpper
