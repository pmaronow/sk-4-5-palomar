module
public import Paper.ParisiHJB

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory

namespace SKUpper

def ScalarSpeedComparisonSpeedFunctionalChangeStatement : Prop :=
  ∀ (β d₁ d₂ : ℝ), 1 < β →
    d₁ ∈ Icc (β ^ 2 / 2) (β ^ 2) → d₂ ∈ Icc (β ^ 2 / 2) (β ^ 2) →
    ∀ (μ : Paper.ParisiMeasure) (A : ℝ → Paper.BrownianSample → ℝ),
      Paper.IsParisiAdmissibleControl A →
      |Paper.parisiControlObjective Paper.canonicalBrownianMeasure (Real.sqrt d₁) 0
          (Paper.canonicalBrownian 1) A μ -
        Paper.parisiControlObjective Paper.canonicalBrownianMeasure (Real.sqrt d₂) 0
          (Paper.canonicalBrownian 1) A μ| ≤ (5 / 2 : ℝ) * |d₁ - d₂|

end SKUpper
