module
public import SX.Errors.Statements.Odd

@[expose] public section
open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Scalar Thermal

def ErrReflectionStatement : Prop :=
  ∀ (β : ℝ), β ≠ 0 → ∀ (μ : Paper.ParisiMeasure) (q : Level) (X : Type)
    (T : CompactTree X) (y : ℝ),
    scalarTreeValue β μ q T (-y) = (-1:ℝ)^T.labels.card * scalarTreeValue β μ q T y

def ErrOddZeroStatement : Prop :=
  ∀ (β : ℝ), β ≠ 0 → ∀ (μ : Paper.ParisiMeasure) (q : Level) (X : Type)
    (T : CompactTree X) (keep : X → Bool), errOddChild keep T →
    maskedScalarTree β μ q keep T 0 = 0

def ErrSpatialStatement : Prop :=
  ∀ (β : ℝ), β ≠ 0 → ∀ (μ : Paper.ParisiMeasure) (q : Level) (X : Type)
    (n : ℕ) (T : CompactTree X), T.size ≤ n → ∀ (keep : X → Bool),
    maskedScalarTree β μ q keep T 0 = 0 →
    ∀ y, |maskedScalarTree β μ q keep T y| ≤ scalarTreeSlopeCap β n * |y|

def ErrOddSlopeStatement : Prop :=
  ∀ (β : ℝ), β ≠ 0 → ∀ (μ : Paper.ParisiMeasure) (q : Level) (X : Type)
    (n : ℕ) (T : CompactTree X), T.size ≤ n → ∀ (keep : X → Bool), errOddChild keep T →
    ∀ y, |maskedScalarTree β μ q keep T y| ≤ scalarTreeSlopeCap β n * |y|

def errFieldCap (β : ℝ) (n : ℕ) (y : ℝ) := min 1 ((scalarTreeSlopeCap β n)^2*y^2)

def ErrOddTransportStatement : Prop :=
  ∀ (β : ℝ), β ≠ 0 → ∀ (μ : Paper.ParisiMeasure) (X : Type) (S : Spine X),
    scalarSpineOrdered 0 S → ∀ (q : Level), S.cut 0 ≤ q →
    ∀ (n : ℕ) (U V : CompactTree X) (keep : X → Bool),
    (∀ y, |maskedScalarTree β μ q keep U y| ≤ scalarTreeSlopeCap β n * |y|) →
    (∀ y, |maskedScalarTree β μ q keep V y| ≤ scalarTreeSlopeCap β n * |y|) →
    |scalarSelected β μ keep (S.plug (fork₂ q U V))| ≤
      compactTransition β μ 0 q (errFieldCap β n) 0

def ErrFieldMomentStatement : Prop :=
  ∀ (β : ℝ), β ≠ 0 → ∀ (μ : Paper.ParisiMeasure) (q : Level) (n : ℕ),
    compactTransition β μ 0 q (errFieldCap β n) 0 ≤ errOddCap β n * (q:ℝ)

def errOddBoth {X : Type} (U V : CompactTree X) (A : X → Bool) :=
  errOddChild A U ∧ errOddChild A V

def errTripleMask {X : Type} (A B C : X → Bool) := fun x => (A x || B x) || C x

def ErrConnectedArithmeticStatement : Prop :=
  ∀ (X : Type) (A B C : X → Bool) (f : (X → Bool) → ℝ) (H : ℝ),
    (∀ K, |f K| ≤ 1) →
    |f A| ≤ H → |f B| ≤ H → |f C| ≤ H → |f (errTripleMask A B C)| ≤ H →
    |f (errTripleMask A B C) - f A * f (fun x => B x || C x) -
      f B * f (fun x => A x || C x) - f (fun x => A x || B x) * f C +
      2*(f A * f B * f C)| ≤ 6*H

def ErrConnectedStatement : Prop :=
  ∀ (β : ℝ), β ≠ 0 → ∀ (μ : Paper.ParisiMeasure) (X : Type) (q : Level)
    (n : ℕ) (U V : CompactTree X), U.size ≤ n → V.size ≤ n →
    ∀ A B C : X → Bool, errOddBoth U V A → errOddBoth U V B → errOddBoth U V C →
    errOddBoth U V (errTripleMask A B C) →
    |scalarThreeConnected β μ A B C (fork₂ q U V)| ≤ 6*(errOddCap β n * (q:ℝ))

def ErrFreshParityStatement : Prop :=
  ∀ (X : Type) (U V : CompactTree X) (r : ℕ) (keep : Fin r → X → Bool) (c : Fin r → ℕ),
    (∑ i, c i) = 3 →
    (∀ i, (selectTreeMarks (keep i) U).labels.card % 2 = c i % 2 ∧
      (selectTreeMarks (keep i) V).labels.card % 2 = c i % 2) →
    ∃ i, errOddBoth U V (keep i)

end
end SKSharp
