module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace SKPortable

noncomputable def absoluteDensity {α : Type} [MeasurableSpace α]
    (μ : Measure α) (b : α → ℝ) : Measure α :=
  μ.withDensity (fun x => ENNReal.ofReal |b x|)

def SignedDensityVariationStatement : Prop :=
  ∀ (α β : Type) [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (b : α → ℝ) (A : Set α) (p : α → β),
    Integrable b μ → MeasurableSet A → Measurable p →
    ((μ.withDensityᵥ b).restrict A).variation = (absoluteDensity μ b).restrict A ∧
      (((μ.withDensityᵥ b).restrict A).map p).variation ≤
        ((absoluteDensity μ b).restrict A).map p

def SelectedDensityVariationSumStatement : Prop :=
  ∀ (α β : Type) [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (n m : ℕ) (b : Fin n → α → ℝ)
    (A : Fin n → Fin m → Set α) (p : α → β) (B : α → ℝ≥0∞),
    (∀ i, Integrable (b i) μ) → Measurable p → Measurable B →
    (∀ i j, MeasurableSet (A i j)) →
    (∀ i, Pairwise (fun j k => Disjoint (A i j) (A i k))) →
    (∀ᵐ x ∂μ, (∑ i, ENNReal.ofReal |b i x|) ≤ B x) →
    (∑ i, ∑ j, (((μ.withDensityᵥ (b i)).restrict (A i j)).map p).variation) ≤
      (μ.withDensity B).map p

def ReverseSelectorProductVariationStatement : Prop :=
  ∀ (α ρ β : Type) [MeasurableSpace α] [MeasurableSpace ρ] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (rank : Measure ρ) [IsFiniteMeasure rank]
    (n m : ℕ) (b : Fin n → α → ℝ) (w : Fin n → Fin m → α × ρ → ℝ) (p : α → β),
    (∀ i, Integrable (b i) μ) → Measurable p →
    (∀ i j, Measurable (w i j)) →
    (∀ i j, Integrable (fun z : α × ρ => b i z.1 * w i j z) (μ.prod rank)) →
    (∀ i, ∀ᵐ x ∂μ, (∑ j, ∫⁻ r, ENNReal.ofReal |w i j (x, r)| ∂rank) ≤ 1) →
    (∑ i, ∑ j,
      (((μ.prod rank).withDensityᵥ (fun z : α × ρ => b i z.1 * w i j z)).map
        (p ∘ Prod.fst)).variation) ≤ (∑ i, absoluteDensity μ (b i)).map p

def earlierDiagonal {α : Type} (z : α × α) : α × α := (z.2, z.2)

def DiagonalVariationMarginalsStatement : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (n : ℕ) (ν : Fin n → SignedMeasure (α × α))
    (π : Measure (α × α)),
    (∑ i, (ν i).variation) ≤ π →
    (∑ i, ((ν i).map earlierDiagonal).variation.map Prod.fst) ≤ π.map Prod.snd ∧
    (∑ i, ((ν i).map earlierDiagonal).variation.map Prod.snd) ≤ π.map Prod.snd

def CommonPreimageDiagonalIntegralStatement : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (π : Measure (α × α))
    (a F G : α × α → ℝ),
    Measurable F → Measurable G →
    Integrable a π → Integrable (fun z => a z * F (earlierDiagonal z)) π →
    Integrable (fun z => a z * G z) π →
    let ν : SignedMeasure (α × α) := π.withDensityᵥ a
    let B := ContinuousLinearMap.mul ℝ ℝ
    (ν.map earlierDiagonal).integral F B - ν.integral G B =
      ∫ z, a z * (F (earlierDiagonal z) - G z) ∂π

def WeightedRectangleFactorStatement : Prop :=
  ∀ (α β : Type) [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β) [IsFiniteMeasure ν]
    (f : α → ℝ) (g : β → ℝ) (b : ℝ),
    0 < b → Integrable f μ → Integrable g ν →
    Integrable (fun z : α × β => f z.1 * g z.2) ((ENNReal.ofReal b)⁻¹ • μ.prod ν) ∧
    (∫ z : α × β, f z.1 * g z.2 ∂((ENNReal.ofReal b)⁻¹ • μ.prod ν)) =
      ((∫ x, f x ∂μ) * (∫ y, g y ∂ν)) / b

def FixedMarkCrossingStatement : Prop :=
  ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (π : Measure (ℝ × ℝ)) (T : ℝ≥0∞),
    π.map Prod.snd ≤ ν →
    (∀ᵐ z ∂π, ν (Icc z.2 z.1) ≤ T) →
    ∀ w, π {z | z.2 ≤ w ∧ w ≤ z.1} ≤ T

end SKPortable
