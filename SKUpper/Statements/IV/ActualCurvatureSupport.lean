module
public import SKUpper.Statements.IV.ActualCurvatureParts

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace SKUpper

def ActualCurvatureMomentBoundsStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ (μ : Paper.ParisiMeasure) (p : ℝ),
      p ∈ Icc (0 : ℝ) 1 →
        0 ≤ actualScalarCurvatureA d μ p ∧ actualScalarCurvatureA d μ p ≤ C * p ∧
        0 ≤ actualScalarCurvatureB d μ p ∧ actualScalarCurvatureB d μ p ≤ 1

def ActualCurvatureThirdSquareLipschitzStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ L : ℝ≥0,
    ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ μ : Paper.ParisiMeasure,
      LipschitzOnWith L (actualScalarCurvatureA d μ) (Icc (0 : ℝ) 1)

def ActualCurvatureHessianCubeLipschitzStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ L : ℝ≥0,
    ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ μ : Paper.ParisiMeasure,
      LipschitzOnWith L (actualScalarCurvatureB d μ) (Icc (0 : ℝ) 1)

def ActualCurvatureFourthJetStabilityStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ (μ ν : Paper.ParisiMeasure) (p x : ℝ),
      p ∈ Icc (0 : ℝ) 1 →
        |FRSB.parisiSpatialJet (Real.sqrt d) μ 4 p x - FRSB.parisiSpatialJet β ν 4 p x| ≤
          C * (Paper.parisiCDFDistance μ ν + |d - β ^ 2|)

def ActualCurvatureRootStateStabilityStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ (μ ν : Paper.ParisiMeasure) (p : ℝ),
      p ∈ Icc (0 : ℝ) 1 →
        let Δ := Paper.parisiCDFDistance μ ν + |d - β ^ 2|
        let Z := fun ω => FRSB.optimalStateReal (Real.sqrt d) μ ω p -
          FRSB.optimalStateReal β ν ω p
        Integrable (fun ω => Z ω ^ 2) Paper.canonicalBrownianMeasure ∧
          (∫ ω, Z ω ^ 2 ∂Paper.canonicalBrownianMeasure) ≤ (C * Δ) ^ 2 * p

def ActualCurvatureThirdSquareStabilityStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ (μ ν : Paper.ParisiMeasure) (p : ℝ),
      p ∈ Icc (0 : ℝ) 1 →
        |actualScalarCurvatureA d μ p - actualScalarCurvatureA (β ^ 2) ν p| ≤
          C * (Paper.parisiCDFDistance μ ν + |d - β ^ 2|) * p

end SKUpper
