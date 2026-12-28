module
public import SX.Short.Statements.Panel
public import SX.Short.Statements.PrimitiveBV

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

open SKSharp.Path Thermal QuantitativePaper QuantitativeFollowup

namespace ShortCase
variable {s n} (x : ShortCase s n)
def SquareData (Z : Type) [MeasurableSpace Z] (k : ℕ) :=
  ∀ (χ : Measure Z) [IsFiniteMeasure χ] (t : Z → Level), Measurable t → χ.map t ≤ x.η₀ →
    ∃ b : Budget, b.Valid x.D χ t ∧ b.h = Real.sqrt x.r ∧ b.w = x.W ∧ b.j = 1 ∧
    b.m = order n ∧ x.W^2*b.R ≤ (k:ℝ)*x.star^2 ∧ 4*b.error+b.delay ≤ x.r^(3/20:ℝ)

def BigData (Z : Type) [MeasurableSpace Z] (k : ℕ) :=
  ∀ (χ : Measure Z) [IsFiniteMeasure χ] (t : Z → Level), Measurable t → χ.map t ≤ x.η₀ →
  ∀ m ≤ x.d, ∀ e, 2 < e → Even e → e ≤ 8*(m+3) →
    ∃ b : Budget, ∃ u : ℝ, 0 < u ∧ b.Valid x.D χ t ∧ b.h = Real.sqrt x.r ∧ b.w = x.W ∧ b.j+1 = e ∧
    Moving.primary b u ≤ Sides.price m k ∧ Moving.secondary b u ≤ x.r^12
end ShortCase

def ShortVarianceScaleStatement : Prop := Primitive.VarianceRateStatement → ShortDefectStatement
def ShortSquareDataStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (s : ShortScope) (a : ℕ),
  ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, (k:ℝ) ≤ x.A →
    x.global a → x.SquareData Z k
def ShortBigDataStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (s : ShortScope),
  ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, (k:ℝ) ≤ x.A → x.BigData Z k
def ShortSquareRateStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (s : ShortScope) (a : ℕ),
  ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, (k:ℝ) ≤ x.A →
    x.SquareData Z a → x.BigData Z k → x.Delayed Z k

structure ShortPanelInputs : Prop where
  chart : ShortPanelExistStatement
  labels : ShortPanelLabelsStatement
  trace : ShortPanelTraceStatement
  count : ShortPanelCountStatement
  prune : ShortPruneStatement
  scale : ShortVarianceScaleStatement
  third : ShortThirdStatement
  square : ShortSquareDataStatement
  higher : ShortBigDataStatement
  rates : ShortSquareRateStatement
  far : ShortFarStatement

end
end SKSharp
