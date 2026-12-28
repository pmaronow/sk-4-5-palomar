module
public import SKUpper.Statements.I.HardTrialConstructionParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def increasingHardRanks (O : Trial) : Set ℝ :=
  {w | increasingBlock O ⌊w / endpointWidth O.N⌋₊}

def increasingHardLaw (D : Trial) (μ : Profile D.s) : Measure Level :=
  rankImage D (increasingHardRanks (atProfile D μ))

def FreeLawDensity (D : Trial) (B : ℝ) : Prop :=
  freeMeasure D ≤ ENNReal.ofReal B • levelLength ∧
  (∀ q : Level, freeMeasure D {q} = 0) ∧ cdf D 0 = D.s ∧
  ContinuousOn (cdf D) (Icc (0 : ℝ) 1) ∧
  ∀ (a b : ℝ), a ∈ Icc 0 1 → b ∈ Icc 0 1 → a ≤ b →
    cdf D b - cdf D a ≤ B * (b - a)

def HardIncreasingLawDominationStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (μ : Profile D.s),
    1 < D.β → HardWindow D K → HardTrialAgainst D μ →
    increasingHardLaw D μ ≤
      ENNReal.ofReal (2 * centerSlopeDenom D.N D.ρ) • levelLength ∧
    ∀ η : Measure Level, η ≤ increasingHardLaw D μ →
      η ≤ ENNReal.ofReal (2 * centerSlopeDenom D.N D.ρ) • levelLength

end SKUpper
