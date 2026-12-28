module
public import SKUpper.Statements.I.HardTrialConstructionParts

@[expose] public section
noncomputable section
open Set
namespace SKUpper

def atFieldTime (D : Trial) (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) : Trial :=
  { D with ρ := ρ, timeRange := hρ }

def ObjectiveAllowance (D : Trial) (b : ℝ) : Prop :=
  0 ≤ b ∧ trialObjectiveExcess D ≤ fieldSpeed D.β D.ρ / 4 * b^2

def HalfTimeSecantStatement : Prop :=
  ∀ (D : Trial) (b : ℝ) (ht : D.ρ / 2 ∈ Icc (0 : ℝ) 1) (μ : Profile D.s),
    D.ρ ∈ Ioo (0 : ℝ) 1 → ObjectiveAllowance D b →
    Ordinary (atProfile (atFieldTime D (D.ρ / 2) ht) μ) →
    defect D ≤ defect (atProfile (atFieldTime D (D.ρ / 2) ht) μ) + 2 * b^2

def RightScalarSecantStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (b : ℝ),
      D.β = β → Standing K D.N → D.s = scheduledFloor D.N D.β → 0 < D.ρ →
      ObjectiveAllowance D b →
      scalarExcess D.β D.profile.val ≤
        C * D.s^5 + D.β^2 / 4 * (D.ρ * b^2 + (1 - D.ρ) * defect D)

def TwoSecantUniformBudgetStatement : Prop :=
  ∀ (β K₀ : ℝ), 1 < β → 0 ≤ K₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (b : ℝ),
      D.β = β → Standing K D.N → D.s = scheduledFloor D.N D.β →
      D.ρ ∈ Icc (hardStart D.N) (stableStart D.N) → ObjectiveAllowance D b →
      (∀ (ht : D.ρ / 2 ∈ Icc (0 : ℝ) 1) (μ : Profile D.s),
        Ordinary (atProfile (atFieldTime D (D.ρ / 2) ht) μ) →
          defect (atProfile (atFieldTime D (D.ρ / 2) ht) μ) ≤ C * baseDefect D.N β D.ρ) ∧
      (b^2 ≤ K₀ * baseDefect D.N β D.ρ →
        scalarExcess β D.profile.val + paddedDefect D ≤ C * baseDefect D.N β D.ρ)

def TwoSecantBudgetStatement : Prop :=
  HalfTimeSecantStatement ∧ RightScalarSecantStatement ∧ TwoSecantUniformBudgetStatement

end SKUpper
