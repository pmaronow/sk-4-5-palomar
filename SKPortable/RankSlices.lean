module

public import SKPortable.Quantiles
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SKPortable

def sliceMass (b : ℝ) (j : ℕ) : ℝ :=
  b / (2 : ℝ)^j

def dyadicSlice (η : Measure RankLevel) (j : ℕ) : Measure RankLevel :=
  let b := η.real univ
  rankSlice η (b - 2 * sliceMass b j) (b - sliceMass b j)

def rectangleLaw (η : Measure RankLevel) (j : ℕ) : Measure (RankLevel × RankLevel) :=
  (ENNReal.ofReal (sliceMass (η.real univ) (j + 1)))⁻¹ •
    (dyadicSlice η (j + 1)).prod (dyadicSlice η j)

def normalizedRectangleLaw (η : Measure RankLevel) (j : ℕ) : Measure (RankLevel × RankLevel) :=
  (ENNReal.ofReal (sliceMass (η.real univ) j))⁻¹ • rectangleLaw η j

def truncatedRectangleLaw (η : Measure RankLevel) (J : ℕ) :
    Measure (RankLevel × RankLevel) :=
  ∑ i ∈ Finset.range J, rectangleLaw η (i + 1)

def DyadicRankPartitionStatement : Prop :=
  ∀ (η : Measure RankLevel) (J : ℕ), η univ < ⊤ →
    let b := η.real univ
    (∑ i ∈ Finset.range J, dyadicSlice η (i + 1)) + rankSlice η (b - sliceMass b J) b = η ∧
    (∑ i ∈ Finset.range J, dyadicSlice η (i + 2)) =
      rankSlice η (b / 2) (b - sliceMass b (J + 1)) ∧
    (rankSlice η (b - sliceMass b J) b) univ = ENNReal.ofReal (sliceMass b J)

def RectangleMassMarginalsStatement : Prop :=
  ∀ (η : Measure RankLevel) (j : ℕ), η univ < ⊤ → 0 < η.real univ → 1 ≤ j →
    let μ := rectangleLaw η j
    μ.map Prod.snd = dyadicSlice η j ∧
    μ.map Prod.fst = (2 : ℝ≥0∞) • dyadicSlice η (j + 1) ∧
    μ univ = ENNReal.ofReal (sliceMass (η.real univ) j) ∧
    IsProbabilityMeasure (normalizedRectangleLaw η j)

def RectangleStrictOrderStatement : Prop :=
  ∀ (η : Measure RankLevel) (j : ℕ), η univ < ⊤ → 0 < η.real univ →
    (∀ q : RankLevel, η {q} = 0) → 1 ≤ j →
    (∀ᵐ z ∂rectangleLaw η j, z.2 < z.1) ∧
    (∀ᵐ z ∂normalizedRectangleLaw η j, z.2 < z.1)

def RectangleTruncationStatement : Prop :=
  ∀ (η : Measure RankLevel) (J : ℕ), η univ < ⊤ →
    let b := η.real univ
    let μ := truncatedRectangleLaw η J
    μ.map Prod.snd + rankSlice η (b - sliceMass b J) b = η ∧
    μ.map Prod.fst ≤ (2 : ℝ≥0∞) • η ∧
    μ univ = ENNReal.ofReal (b - sliceMass b J) ∧
    (0 < J → (μ = 0 ↔ η = 0))

def RectangleParityScheduleStatement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (η : ℕ → Measure RankLevel) (piece index : Fin n → ℕ)
    (sample : Fin n → Ω → RankLevel × RankLevel),
    (∀ i, (η (piece i)) univ < ⊤ ∧ 0 < (η (piece i)).real univ ∧
      (∀ q : RankLevel, (η (piece i)) {q} = 0) ∧ 1 ≤ index i ∧
      Measurable (sample i) ∧
      P.map (sample i) = normalizedRectangleLaw (η (piece i)) (index i)) →
    (∀ i j, i < j → piece i ≤ piece j) →
    (∀ i j, i < j → piece i = piece j → index i < index j ∧ index i % 2 = index j % 2) →
    (∀ i j, i < j → piece i < piece j →
      ∀ p ∈ (η (piece i)).support, ∀ q ∈ (η (piece j)).support, p ≤ q) →
    ∀ᵐ ω ∂P,
      (∀ i, (sample i ω).2 < (sample i ω).1) ∧
      (∀ i j, i < j → (sample i ω).1 ≤ (sample j ω).2)

def RectangleMarginalsStatement : Prop :=
  ∀ (η : Measure RankLevel) (j : ℕ), η univ < ⊤ → 0 < η.real univ → 1 ≤ j →
    (rectangleLaw η j).map Prod.snd = dyadicSlice η j ∧
    (rectangleLaw η j).map Prod.fst = (2 : ℝ≥0∞) • dyadicSlice η (j + 1) ∧
    ((∀ p : RankLevel, η {p} = 0) → ∀ᵐ z ∂rectangleLaw η j, z.2 < z.1)

end SKPortable
