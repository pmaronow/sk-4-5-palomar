module
public import SKUpper.Statements.I.HardTrialBudget
public import SKUpper.Statements.I.ObjectiveSecant
public import SKUpper.Statements.I.HardTrialGeometryParts

@[expose] public section
noncomputable section
open Set
open scoped BigOperators
namespace SKUpper

def MiddleCenterGeometryStatement : Prop :=
  ∀ (O : Trial) (K : Constants O.β), 1 < O.β → MiddleWindow O K → Ordinary O →
    IsCenter O.s (middleCenter O) ∧
    CenterRadius O (middleCenter O) (rampWeight O.N) ∧
    RankSlope (middleCenter O) (Ioo 0 (1 - O.s)) (rampWeight O.N / (1 - O.s))

def MiddleNodeAllowanceStatement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (N : ℕ), Standing K N →
    (∑ j ∈ doublingNodes (middleStart N K.cutoff) (stableStart N),
      (doublingStep (middleStart N K.cutoff) (stableStart N) j).1 * (rampWeight N)^2) ≤
        2 * stableStart N * (rampWeight N)^2

def MiddleTrialFreeLawDensityStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (μ : Profile D.s),
    1 < D.β → MiddleWindow D K → Ordinary (atProfile D μ) →
    Penalized D (middleCenter (atProfile D μ)) → FreeLawDensity D (2 * (1 - D.s) / rampWeight D.N)

def MiddleTrialCoreStatement : Prop :=
  MiddleCenterGeometryStatement ∧
  (∀ (O : Trial) (K : Constants O.β), 1 < O.β → MiddleWindow O K → Ordinary O →
    ∃ μ : Profile O.s, Penalized (atProfile O μ) (middleCenter O)) ∧
  ∀ (D : Trial) (K : Constants D.β) (μ : Profile D.s),
    1 < D.β → MiddleWindow D K → Ordinary (atProfile D μ) →
    Penalized D (middleCenter (atProfile D μ)) →
    FixedCenterBudget D (middleCenter (atProfile D μ)) (rampWeight D.N) ∧
    FreeLawDensity D (2 * (1 - D.s) / rampWeight D.N) ∧
    ForwardObjectiveSecant D (rampWeight D.N)

def MiddleTrialDefectBudgetStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β), D.β = β → C ≤ K.defectFactor →
      MiddleWindow D K → MiddleTrial D →
        ExactTrialBudget D (rampWeight D.N) C ∧
        scalarExcess β D.profile.val + defect D ≤ C * baseDefect D.N β D.ρ ∧
        scalarExcess β D.profile.val + paddedDefect D + D.s^5 + (rampWeight D.N)^2 ≤
          middleDefectBudget D K

def MiddleTrialConstructionStatement : Prop :=
  MiddleTrialCoreStatement ∧ MiddleTrialDefectBudgetStatement ∧ MiddleNodeAllowanceStatement

end SKUpper
