module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SKPortable

universe u v

def ProductProjectionSectionsStatement : Prop :=
  ∀ {Θ : Type u} {Ω : Type v} [mΘ : MeasurableSpace Θ] [mΩ : MeasurableSpace Ω]
    (ρ : Measure Θ) [IsFiniteMeasure ρ] (P : Measure Ω) [IsFiniteMeasure P]
    (G : MeasurableSpace Ω) (f : Θ × Ω → ℝ),
    G ≤ mΩ → Integrable f (@Measure.prod Θ Ω mΘ mΩ ρ P) →
    let projected := condExp (mΘ.prod G) (@Measure.prod Θ Ω mΘ mΩ ρ P) f
    ∀ᵐ θ ∂ρ, (fun ω => projected (θ, ω)) =ᵐ[P] condExp G P (fun ω => f (θ, ω))

def ConditionalFubiniStatement : Prop :=
  ∀ {Θ : Type u} {Ω : Type v} [mΘ : MeasurableSpace Θ] [mΩ : MeasurableSpace Ω]
    (ρ : Measure Θ) [IsFiniteMeasure ρ] (P : Measure Ω) [IsFiniteMeasure P]
    (G : MeasurableSpace Ω) (f g : Θ × Ω → ℝ),
    G ≤ mΩ → Integrable f (@Measure.prod Θ Ω mΘ mΩ ρ P) → Integrable g (@Measure.prod Θ Ω mΘ mΩ ρ P) →
    (∀ᵐ θ ∂ρ, (fun ω => g (θ, ω)) =ᵐ[P] condExp G P (fun ω => f (θ, ω))) →
    condExp G P (fun ω => ∫ θ, f (θ, ω) ∂ρ) =ᵐ[P] fun ω => ∫ θ, g (θ, ω) ∂ρ

def RankFiberL2ContractionStatement : Prop :=
  ∀ {Θ : Type u} {Ω : Type v} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (ρ : Measure Θ) [IsFiniteMeasure ρ] (q : Θ → Ω) (w : Θ → ℝ),
    Measurable q → MemLp w 2 ρ →
    ∃ g : Ω → ℝ, Measurable g ∧ MemLp g 2 (ρ.map q) ∧
      (ρ.withDensityᵥ w).map q = (ρ.map q).withDensityᵥ g ∧
      (∫ z, g z ^ 2 ∂(ρ.map q)) ≤ ∫ r, w r ^ 2 ∂ρ

end SKPortable
