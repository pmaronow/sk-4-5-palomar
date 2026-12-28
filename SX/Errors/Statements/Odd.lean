module
public import SX.Errors.Statements.Checks
public import KScalarTreeSlope
public import ShortThermalSize
public import UQScalarOddBound

@[expose] public section
open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Scalar Thermal

def errOddCap (β : ℝ) (n : ℕ) :=
  (scalarTreeSlopeCap β n)^2 * scalarFieldSquareConstant β

def errOddChild {X : Type} (keep : X → Bool) (T : CompactTree X) : Prop :=
  Odd (selectTreeMarks keep T).labels.card

def ErrOddForkStatement : Prop :=
  ∀ (β : ℝ), β ≠ 0 → ∀ (μ : Paper.ParisiMeasure) (X : Type) (S : Spine X),
    scalarSpineOrdered 0 S → ∀ (q : Level), S.cut 0 ≤ q →
    ∀ (n : ℕ) (U V : CompactTree X), U.size ≤ n → V.size ≤ n →
    ∀ (keep : X → Bool), errOddChild keep U → errOddChild keep V →
    |scalarSelected β μ keep (S.plug (fork₂ q U V))| ≤ errOddCap β n * (q:ℝ)

def ErrFreshTestStatement : Prop :=
  ∀ (β : ℝ), β ≠ 0 → ∀ (μ : Paper.ParisiMeasure) (X : Type) (S : Spine X),
    scalarSpineOrdered 0 S → ∀ (q : Level), S.cut 0 ≤ q →
    ∀ (n : ℕ) (U V : CompactTree X), U.size ≤ n → V.size ≤ n →
    ∀ (r : ℕ) (keep : Fin r → X → Bool) (c : Fin r → ℕ),
    (∑ i, c i) = 3 →
    (∀ i, (selectTreeMarks (keep i) U).labels.card % 2 = c i % 2 ∧
      (selectTreeMarks (keep i) V).labels.card % 2 = c i % 2) →
    |∏ i, scalarSelected β μ (keep i) (S.plug (fork₂ q U V))| ≤ errOddCap β n * (q:ℝ)

end
end SKSharp
