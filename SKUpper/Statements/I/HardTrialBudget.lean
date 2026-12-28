module
public import SKUpper.Statements.I.HardTrialConstruction
public import SKUpper.Statements.I.TwoSecantBudget

@[expose] public section
noncomputable section
open MeasureTheory
open Set
namespace SKUpper

def ExactTrialBudget (D : Trial) (b C : ℝ) : Prop :=
  (∀ (ht : D.ρ / 2 ∈ Icc (0 : ℝ) 1) (μ : Profile D.s),
    Ordinary (atProfile (atFieldTime D (D.ρ / 2) ht) μ) →
    defect D ≤ defect (atProfile (atFieldTime D (D.ρ / 2) ht) μ) + 2 * b^2) ∧
  scalarExcess D.β D.profile.val ≤
    C * D.s^5 + D.β^2 / 4 * (D.ρ * b^2 + (1 - D.ρ) * defect D)

def HardRadiusScaleStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (D : Trial) (K : Constants D.β), D.β = β → HardWindow D K →
      (hardRadius D.N D.ρ)^2 ≤ C * baseDefect D.N β D.ρ

def HardTrialBudgetStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (μ : Profile D.s),
      D.β = β → HardWindow D K → HardTrialAgainst D μ →
      ExactTrialBudget D (hardRadius D.N D.ρ) C ∧
      (∫ q, (expectedSelfOverlap D q - (q : ℝ))^2 ∂freeMeasure D) ≤ (hardRadius D.N D.ρ)^2 ∧
      scalarExcess β D.profile.val + defect D ≤ C * baseDefect D.N β D.ρ

end SKUpper
