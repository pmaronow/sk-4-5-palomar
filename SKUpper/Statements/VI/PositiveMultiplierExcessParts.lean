module
public import SKUpper.Definitions.Local.VI.ScalarMixture
public import HexagonPaper.ScalarVarianceMartingaleDecay

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SKUpper

def PositiveMultiplierExcessGridMixtureDerivativeStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (μ ν : Paper.ParisiMeasure) (n : ℕ),
      ∃ (mix : ℝ → Paper.ParisiMeasure) (v : ℝ → ℕ → ℝ → ℝ → ℝ),
      IsScalarGridMixture μ ν n mix ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, ∀ (x : ℝ) (j : ℕ), j ≤ 2 →
        let P := scalarCDFPrimitive (Paper.parisiGridMeasure μ n)
          (Paper.parisiGridMeasure ν n)
        HasDerivWithinAt (fun t => FRSB.parisiSpatialJet β (mix t) j q x)
          (v θ j q x) (Icc 0 1) θ ∧
        |v θ j q x - β^2/2 * P q *
            iteratedDeriv j (fun y => (FRSB.parisiSpatialJet β (mix θ) 1 q y)^2) x| ≤
          C * ∫ t in q..1, |P t|

def PositiveMultiplierExcessCompensatedFlowStabilityStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (μ ν : Paper.ParisiMeasure) (n : ℕ) (mix : ℝ → Paper.ParisiMeasure),
      IsScalarGridMixture μ ν n mix →
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
        ∃ U : Paper.BrownianSample → ℝ,
          (∀ ω, HasDerivWithinAt (fun t => FRSB.optimalStateReal β (mix t) ω q)
            (U ω) (Icc 0 1) θ) ∧
          let μn := Paper.parisiGridMeasure μ n
          let νn := Paper.parisiGridMeasure ν n
          let T := fun ω => U ω + β^2 * scalarCDFPrimitive μn νn q * FRSB.M β (mix θ) q ω
          MemLp T 2 Paper.canonicalBrownianMeasure ∧
          (∫ ω, T ω ^ 2 ∂Paper.canonicalBrownianMeasure) ≤
            C * scalarCDFPrimitiveL2 μn νn ^ 2

def PositiveMultiplierExcessGridComparisonStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (μ ν : Paper.ParisiMeasure) (n : ℕ) (q : Level),
      let μn := Paper.parisiGridMeasure μ n
      let νn := Paper.parisiGridMeasure ν n
      ∃ A ∈ Icc (0 : ℝ) (2*β^4),
        |HexagonPaper.scalarVarianceK (β^2) μn q -
            HexagonPaper.scalarVarianceK (β^2) νn q -
            A * scalarCDFPrimitive μn νn q| ≤ C * scalarCDFPrimitiveL2 μn νn

def PositiveMultiplierExcessSemiconcavityLimitStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (μ ν : Paper.ParisiMeasure) (q : Level),
      HexagonPaper.scalarVarianceK (β^2) μ q -
          HexagonPaper.scalarVarianceK (β^2) ν q ≤
        C * (max 0 (scalarCDFPrimitive μ ν q) + scalarCDFPrimitiveL2 μ ν)

def PositiveMultiplierExcessReferencePrimitiveStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∀ μ : Paper.ParisiMeasure,
    (∫ q in (0 : ℝ)..1, scalarCDFPrimitive μ (FRSB.parisiMinimizer β 0) q ^ 2) ≤
      C * scalarExcess β μ

def PositiveMultiplierExcessMultiplierInterpolationStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Paper.ParisiMeasure) (q : Level),
      let ν := FRSB.parisiMinimizer β 0
      max 0 (scalarCDFPrimitive μ ν q) + scalarCDFPrimitiveL2 μ ν ≤
        C * scalarExcess β μ ^ (2/5 : ℝ)

end SKUpper
