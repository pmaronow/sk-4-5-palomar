module
public import SKUpper.Statements.I.HardTrialGeometryParts
public import SKUpper.Definitions.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def occupiedConstantParents (D : Trial) (μ : Profile D.s) (j : ℕ) : Set ℕ :=
  {i | constantParent (atProfile D μ) i ∧
    0 < rankImage D (blockInterior D.N D.s i) (cdfBand D j)}

def HardTrialConstantBandCountStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (μ : Profile D.s),
    1 < D.β → HardWindow D K → HardTrialAgainst D μ →
    ∀ j : ℕ, (occupiedConstantParents D μ j).Finite ∧
      ((occupiedConstantParents D μ j).ncard : ℝ) ≤ 3 + 2 * bandValue D.s j / endpointWidth D.N

def HardTrialFreeLawDensityStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (μ : Profile D.s),
    1 < D.β → HardWindow D K → HardTrialAgainst D μ →
    FreeLawDensity D (2 * (1 - D.s) / rampWeight D.N)

def HardTrialGeometryStatement : Prop :=
  HardTrialFreeLawDensityStatement ∧ HardIncreasingLawDominationStatement ∧
    HardTrialConstantBandCountStatement

end SKUpper
