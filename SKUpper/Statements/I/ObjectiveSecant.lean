module
public import SKUpper.Statements.I.TwoSecantBudget

@[expose] public section
noncomputable section
open Set
namespace SKUpper

def ForwardObjectiveSecant (D : Trial) (b : ℝ) : Prop :=
  ∀ ρ' ∈ Icc D.ρ 1,
    fieldMinimum D.N D.β ρ' D.s - fieldMinimum D.N D.β D.ρ D.s ≤
      D.β^2 / 4 * ((ρ' - D.ρ) * defect D + D.ρ * b^2)

def ObjectiveSecantStatement : Prop :=
  ∀ (D : Trial) (b : ℝ), 0 < D.ρ → ObjectiveAllowance D b → ForwardObjectiveSecant D b

end SKUpper
