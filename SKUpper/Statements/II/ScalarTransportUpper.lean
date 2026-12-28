module
public import SKUpper.Definitions.Profile
public import HexagonPaper.ScalarVarianceMartingaleDecay

@[expose] public section
noncomputable section
open MeasureTheory

namespace SKUpper

def ScalarTransportUpperStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∀ μ ν : Paper.ParisiMeasure,
    Paper.parisiPDEFunctional β 0 ν - Paper.parisiPDEFunctional β 0 μ ≤
      β ^ 2 / 2 * (∫ r, ((totalQuantile μ r : ℝ) -
        HexagonPaper.scalarVarianceGamma (β ^ 2) μ (totalQuantile μ r : ℝ)) *
        ((totalQuantile ν r : ℝ) - (totalQuantile μ r : ℝ)) ∂freeRanks 0) +
      β ^ 2 / 4 * (∫ r, ((totalQuantile ν r : ℝ) - (totalQuantile μ r : ℝ)) ^ 2 ∂freeRanks 0)

end SKUpper
