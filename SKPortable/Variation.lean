module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.Probability.Process.Filtration

@[expose] public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace SKPortable

def ZeroExtensionVariationStatement : Prop :=
  ∀ (f : ℝ → ℝ) (s : Set ℝ) (B : ℝ≥0),
    OrdConnected s → (∀ x ∈ s, ‖f x‖ ≤ (B : ℝ)) →
    eVariationOn (s.indicator f) univ ≤ eVariationOn f s + 2 * (B : ℝ≥0∞)

def RankCompositionVariationStatement : Prop :=
  ∀ (f q : ℝ → ℝ) (s t : Set ℝ), MonotoneOn q s → MapsTo q s t →
    eVariationOn (f ∘ q) s ≤ eVariationOn f t

def AtomMassVariationStatement : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
    eVariationOn (fun x => (μ {x}).toReal) univ ≤ 2 * μ univ

def FiniteProductVariationStatement : Prop :=
  ∀ (n : ℕ) (f : Fin n → ℝ → ℝ) (s : Set ℝ) (B : Fin n → ℝ≥0),
    (∀ i x, x ∈ s → ‖f i x‖ ≤ (B i : ℝ)) →
    eVariationOn (fun x => ∏ i, f i x) s ≤
      ∑ i, (∏ j ∈ (Finset.univ.erase i), (B j : ℝ≥0∞)) * eVariationOn (f i) s

def OrderedOscillationVariationStatement : Prop :=
  ∀ (n : ℕ) (f : ℝ → ℝ) (s : Set ℝ) (a b : Fin n → ℝ),
    (∀ i, Icc (a i) (b i) ⊆ s) →
    (∀ i j, i < j → b i ≤ a j) →
    (∑ i, eVariationOn f (Icc (a i) (b i))) ≤ eVariationOn f s

def ContinuousVariationCoordinateStatement : Prop :=
  ∀ (a b : ℝ) (f G : ℝ → ℝ) (C : ℝ≥0), a ≤ b →
    ContinuousOn G (Icc a b) →
    (∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      eVariationOn f (Icc x y) ≤ ENNReal.ofReal ((C : ℝ) * (G y - G x))) →
    let V : ℝ → ℝ := fun y => (eVariationOn f (Icc a y)).toReal
    ContinuousOn V (Icc a b) ∧ MonotoneOn V (Icc a b) ∧
      ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
        V y - V x = (eVariationOn f (Icc x y)).toReal

def VariationBinHeightStatement : Prop :=
  ∀ (f : ℝ → ℝ) (s : Set ℝ) (height : ℝ), 0 < height →
    eVariationOn f s ≤ ENNReal.ofReal (height / 4) →
    (∀ x ∈ s, height ≤ |f x| → |f x| ≤ 2 * height →
      ∀ y ∈ s, 3 * height / 4 ≤ |f y| ∧ |f y| ≤ 9 * height / 4 ∧
        0 < f x * f y) ∧
    (∀ x ∈ s, 2 * height < |f x| → ∀ y ∈ s, height < |f y|)

def ConditionalProductVariationStatement : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (ℱ : Filtration ℝ m) (Z W : Ω → ℝ),
    MemLp Z 2 P → MemLp W 2 P →
    eVariationOn (fun t => ∫ ω, (condExp (ℱ t) P Z ω) * (condExp (ℱ t) P W ω) ∂P) univ ≤
      eLpNorm Z 2 P * eLpNorm W 2 P

def RightBVZeroExtensionStatement : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ) (B : ℝ≥0), a < b →
    BoundedVariationOn f (Ico a b) → (∀ x ∈ Ico a b, ‖f x‖ ≤ (B : ℝ)) →
    (∀ x ∈ Ico a b, ContinuousWithinAt f (Ico x b) x) →
    let g := (Ico a b).indicator f
    ∃ ν : SignedMeasure ℝ,
      (∀ x y, x ≤ y → ν (Ioc x y) = g y - g x) ∧
      ν {a} = f a ∧ ν {b} = -Function.leftLim f b ∧
      ν.variation univ ≤ eVariationOn f (Ico a b) + 2 * (B : ℝ≥0∞)

end SKPortable
