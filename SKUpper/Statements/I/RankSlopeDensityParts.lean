module
public import SKUpper.Definitions.Local.I.FixedCenter

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SKUpper

def RankSlope (C : ℝ → ℝ) (E : Set ℝ) (κ : ℝ) : Prop :=
  ∀ ⦃u v : ℝ⦄, u ∈ E → v ∈ E → u < v → κ * (v - u) ≤ C v - C u

def rankImage (D : Trial) (E : Set ℝ) : Measure Level :=
  ((freeRanks D.s).restrict E).map (freeQuantile D)

def RankSlopeDensityAlmostEverywhereRankSlopeStatement : Prop :=
  ∀ (D : Trial) (C : ℝ → ℝ) (E : Set ℝ) (κ : ℝ),
    Penalized D C → MeasurableSet E → 0 < κ → RankSlope C E κ →
    ∃ good : Set ℝ, MeasurableSet good ∧ (∀ᵐ w ∂freeRanks D.s, w ∈ good) ∧
      RankSlope (canonicalFreeRank D) (E ∩ good ∩ Ioo 0 (1 - D.s)) (κ / 2)

def RankSlopeDensityCanonicalRankDensityStatement : Prop :=
  ∀ (D : Trial) (E good : Set ℝ) (κ : ℝ),
    MeasurableSet E → MeasurableSet good → (∀ᵐ w ∂freeRanks D.s, w ∈ good) →
    0 < κ → RankSlope (canonicalFreeRank D) (E ∩ good ∩ Ioo 0 (1 - D.s)) (κ / 2) →
    ∀ J : Set Level, MeasurableSet J → rankImage D E (Jᶜ) = 0 →
      rankImage D E ≤ ENNReal.ofReal (2 / κ) • levelLength.restrict J

end SKUpper
