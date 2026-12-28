module
public import SKUpper.Statements.I.ObjectiveSecant
public import SKUpper.Statements.I.HardTrialConstruction

@[expose] public section
noncomputable section
open scoped BigOperators
namespace SKUpper

def hardNodeAllowance (N : ℕ) (cutoff : ℝ) : ℝ :=
  ∑ j ∈ doublingNodes (hardStart N) (middleStart N cutoff),
    let ρ := (doublingStep (hardStart N) (middleStart N cutoff) j).1
    ρ * (hardRadius N ρ)^2

def HardNodeAllowanceStatement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (N : ℕ), Standing K N →
    hardNodeAllowance N K.cutoff ≤
      4 * pressureBudget N + 4 * middleStart N K.cutoff * (rampWeight N)^2

def HardTrialStepStatement : Prop :=
  HardNodeAllowanceStatement ∧
    ∀ (D : Trial) (K : Constants D.β) (μ : Profile D.s),
      1 < D.β → HardWindow D K → HardTrialAgainst D μ →
      ForwardObjectiveSecant D (hardRadius D.N D.ρ)

end SKUpper
