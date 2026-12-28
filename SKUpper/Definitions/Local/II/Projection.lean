module
public import Mathlib
public import Paper.RSFunctional

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace SKUpper

def UsualProjectionFiltration {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Paper.Overlap m) : Prop :=
  P.IsComplete ∧ F.IsRightContinuous ∧
    ∀ q (E : Set Ω), P E = 0 → MeasurableSet[F q] E

def JointProjectionVersion {I Ω : Type*} [MeasurableSpace I] [m : MeasurableSpace Ω]
    (μ : Measure I) (P : Measure Ω) (F : Filtration Paper.Overlap m)
    (A : I → Ω → ℝ) (B : ℝ) (V : I → Paper.Overlap → Ω → ℝ) : Prop :=
  Measurable (fun z : I × (Paper.Overlap × Ω) => V z.1 z.2.1 z.2.2) ∧
  (∀ i q x, |V i q x| ≤ B) ∧
  ∀ᵐ i ∂μ,
    (∀ q, V i q =ᵐ[P] P[A i | F q]) ∧
    ∀ᵐ x ∂P, ∀ q, ContinuousWithinAt (fun r => V i r x) (Ici q) q

def MaskedPinBound {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (μ : Measure I) (P : Measure Ω) (A : I → Ω → ℝ) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ (n : ℕ) (E : Fin n → Set I), (∀ j, MeasurableSet (E j)) →
    Pairwise (fun j k => Disjoint (E j) (E k)) →
    (∑ j, lpNorm (fun x => ∫ i, A i x ∂μ.restrict (E j)) 2 P ^ 2) ≤ R ^ 2

structure DepartureGrid where
  last : ℕ
  time : Fin (last + 1) → Paper.Overlap
  timeMono : Monotone time
  select : Paper.Overlap → Fin (last + 1)
  selectMeasurable : Measurable select

def DepartureGridOn {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Paper.Overlap m) (Z : Ω → ℝ) (ε B : ℝ) (G : DepartureGrid) : Prop :=
  G.last + 1 ≤ ⌈ε⁻¹ ^ 2⌉₊ + 2 ∧
  ∀ q, lpNorm (fun x => P[Z | F (G.time (G.select q))] x - P[Z | F q] x) 2 P ≤ ε * B

def DepartureEstimateOn {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (μ : Measure I) (P : Measure Ω) (A : I → Ω → ℝ)
    (V : Paper.Overlap → Ω → ℝ) (d : I → Paper.Overlap) (bound : ℝ) : Prop :=
  let H := fun x => ∫ i, A i x * V (d i) x ∂μ
  Integrable H P ∧ lpNorm H 1 P ≤ bound ∧
  ∀ (W : Ω → ℝ) (C : ℝ), Measurable W → (∀ᵐ x ∂P, |W x| ≤ C) →
    Integrable (fun x => W x * H x) P ∧ |∫ x, W x * H x ∂P| ≤ C * bound

end SKUpper
