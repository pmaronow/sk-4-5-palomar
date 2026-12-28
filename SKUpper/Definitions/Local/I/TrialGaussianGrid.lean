module
public import SKUpper.Definitions.Profile
public import SKUpper.Definitions.Local.I.GaussianVariance
public import QuantitativePaper.VectorEuclideanCoordinates

@[expose] public section
noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SKUpper

def trialGridBlocks (j : ℕ) := QuantitativePaper.vectorDyadicIndex j + 3

abbrev TrialGridCoordinate (D : Trial) (j : ℕ) :=
  QuantitativePaper.VectorGaussianIndex D.N (QuantitativePaper.vectorDyadicIndex j + 1)

def trialGridBlock (D : Trial) (j : ℕ) : TrialGridCoordinate D j → ℕ
  | .inl _ => 0
  | .inr (i, _) => i.val + 1

def trialGridCharacter (D : Trial) (j : ℕ) : TrialGridCoordinate D j → GaussianSpinCharacter D.N
  | .inl none => .constant
  | .inl (some e) => .bond e.val.1 e.val.2
  | .inr (_, i) => .site i

def trialGridVariance (D : Trial) (j : ℕ) (r : ℝ) : TrialGridCoordinate D j → ℝ
  | .inl none => (1 - r) * D.β ^ 2 / 2
  | .inl (some _) => (1 - r) * D.β ^ 2 / (D.N : ℝ)
  | .inr (i, _) =>
    let n := QuantitativePaper.vectorDyadicIndex j
    r * D.β ^ 2 * (Paper.parisiGridSchemeOverlap n (i.val + 1) - Paper.parisiGridSchemeOverlap n i.val)

def trialGridMass (D : Trial) (j i : ℕ) : ℝ :=
  max D.s (Paper.parisiGridSchemeMass D.profile.val (QuantitativePaper.vectorDyadicIndex j) (i - 1))

def trialGridProfile (D : Trial) (j : ℕ) : Paper.ParisiMeasure :=
  Paper.parisiGridMeasure D.profile.val (QuantitativePaper.vectorDyadicIndex j)

def trialGridCompensator (D : Trial) (j : ℕ) : ℝ :=
  D.β ^ 2 / 2 * ∫ q in (0 : ℝ)..1, q * Paper.parisiCDF (trialGridProfile D j) q

end SKUpper
