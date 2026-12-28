module
public import SKUpper.Definitions.Profile
public import HexagonPaper.ScalarVarianceMartingaleDecay

@[expose] public section
noncomputable section

open Set

namespace SKUpper

def PositiveMultiplierExcessStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℝ) (μ : Paper.ParisiMeasure), d ∈ Icc (β^2/2) (β^2) →
      ∀ q : Level, max 0 (HexagonPaper.scalarVarianceK d μ q - 1) ≤
        C * (scalarExcess β μ ^ (2/5 : ℝ) + |d - β^2|)

end SKUpper
