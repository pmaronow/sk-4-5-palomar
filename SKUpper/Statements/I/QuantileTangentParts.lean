module
public import SKUpper.Definitions.Local.I.FixedCenter
public import HexagonPaper.ScalarVarianceMartingaleDecay

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SKUpper

def RankPositionPath (D : Trial) (μ : Profile D.s) (path : ℝ → Profile D.s) : Prop :=
  path 0 = D.profile ∧ path 1 = μ ∧
    ∀ θ ∈ Icc (0 : ℝ) 1, ∀ᵐ w ∂freeRanks D.s,
      canonicalFreeRank (atProfile D (path θ)) w =
        canonicalFreeRank D w + θ * freeRankVelocity D μ w

def freeRankEntropy (D : Trial) : ℝ :=
  trialValue D + fieldSpeed D.β D.ρ / 2 * (∫ x in (0 : ℝ)..1, x * cdf D x)

def QuantileTangentFreePositionVelocityStatement : Prop :=
  ∀ (D : Trial) (μ : Profile D.s), 0 < D.ρ →
    ∃ path : ℝ → Profile D.s, RankPositionPath D μ path ∧
      ∀ path' : ℝ → Profile D.s, RankPositionPath D μ path' →
        HasDerivWithinAt (fun θ => freeRankEntropy (atProfile D (path' θ)))
          (-(fieldSpeed D.β D.ρ / 2) *
            ∫ w, expectedSelfOverlap D (freeQuantile D w) * freeRankVelocity D μ w
              ∂freeRanks D.s) (Icc (0 : ℝ) 1) 0

def QuantileTangentOrderedPositionUpdateStatement : Prop :=
  ∀ (D : Trial) (μ : Profile D.s) (path : ℝ → Profile D.s),
    0 < D.ρ →
    RankPositionPath D μ path →
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun θ => freeRankEntropy (atProfile D (path θ)))

def QuantileTangentCompensatorStatement : Prop :=
  ∀ D : Trial,
    (∫ x in (0 : ℝ)..1, x * cdf D x) =
      (1 - ∫ w, (canonicalFreeRank D w)^2 ∂freeRanks D.s) / 2

def QuantileTangentCompensatorDifferenceStatement : Prop :=
  ∀ (D : Trial) (μ : Profile D.s),
    trialValue (atProfile D μ) - trialValue D =
    freeRankEntropy (atProfile D μ) - freeRankEntropy D +
      fieldSpeed D.β D.ρ / 2 * (∫ w, (canonicalFreeRank D w -
        expectedSelfOverlap D (freeQuantile D w)) * freeRankVelocity D μ w ∂freeRanks D.s) +
      fieldSpeed D.β D.ρ / 4 * rankDistanceSq D.s
        (canonicalFreeRank (atProfile D μ)) (canonicalFreeRank D) +
      fieldSpeed D.β D.ρ / 2 *
        (∫ w, expectedSelfOverlap D (freeQuantile D w) * freeRankVelocity D μ w
          ∂freeRanks D.s)

def QuantileTangentCompensatorReceiptStatement : Prop :=
  QuantileTangentCompensatorStatement ∧ QuantileTangentCompensatorDifferenceStatement

def QuantileTangentUnrestrictedScalarEndpointStatement : Prop :=
  (∀ D : Trial, D.ρ = 1 → ∀ q : Level, expectedSelfOverlap D q =
    HexagonPaper.scalarVarianceGamma (D.β^2) D.profile.val q) ∧
  (∀ (β : ℝ), 0 < β → ∀ μ ν : Paper.ParisiMeasure,
    Paper.parisiPDEFunctional β 0 ν - Paper.parisiPDEFunctional β 0 μ ≤
      β^2 / 2 * (∫ r, (canonicalTotalRank μ r -
        HexagonPaper.scalarVarianceGamma (β^2) μ (canonicalTotalRank μ r)) *
        (canonicalTotalRank ν r - canonicalTotalRank μ r) ∂freeRanks 0) +
      β^2 / 4 * rankDistanceSq 0 (canonicalTotalRank ν) (canonicalTotalRank μ)) ∧
  (∀ (β : ℝ), 0 < β → ∀ μ : Paper.ParisiMeasure,
    β^2 / 4 * (∫ r, (canonicalTotalRank μ r -
        HexagonPaper.scalarVarianceGamma (β^2) μ (canonicalTotalRank μ r))^2
          ∂freeRanks 0) ≤ scalarExcess β μ)

end SKUpper
