module
public import SKUpper.Statements.I.HardTrialConstructionParts

@[expose] public section
noncomputable section
namespace SKUpper

def HardTrialConstructionStatement : Prop :=
  HardTrialCenterGeometryStatement ∧
  (∀ (O : Trial) (K : Constants O.β), 1 < O.β → HardWindow O K → Ordinary O →
    ∃ μ : Profile O.s, HardTrialAgainst (atProfile O μ) O.profile) ∧
  ∀ (D : Trial) (K : Constants D.β) (μ : Profile D.s),
    1 < D.β → HardWindow D K → HardTrialAgainst D μ →
    FixedCenterBudget D (hardCenter (atProfile D μ)) (hardRadius D.N D.ρ) ∧
    FixedCenterParentMoments D (atProfile D μ) (hardRadius D.N D.ρ)

end SKUpper
