module
public import FRSB.ParisiMinimizer

@[expose] public section
noncomputable section
open Set

namespace SKUpper

def ScalarSpeedComparisonStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (d₁ d₂ : ℝ), d₁ ∈ Icc (β ^ 2 / 2) (β ^ 2) →
      d₂ ∈ Icc (β ^ 2 / 2) (β ^ 2) → ∀ μ ν : Paper.ParisiMeasure,
        |Paper.parisiPDEFunctional (Real.sqrt d₁) 0 μ -
          Paper.parisiPDEFunctional (Real.sqrt d₂) 0 ν| ≤
          C * (|d₁ - d₂| + Paper.parisiCDFDistance μ ν)

end SKUpper
