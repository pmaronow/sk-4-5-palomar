module

public import SKPortable.Clipping
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SKPortable

universe u v w

def OrderedIntervals (a b : ℝ) (indices : Finset ℕ) (span : ℕ → ℝ × ℝ) : Prop :=
  (∀ i ∈ indices, a ≤ (span i).1 ∧ (span i).1 ≤ (span i).2 ∧ (span i).2 ≤ b) ∧
  (∀ i ∈ indices, ∀ j ∈ indices, i < j →
    (span i).1 < (span i).2 → (span j).1 < (span j).2 → (span i).2 ≤ (span j).1)

def OrderedListFillingStatement : Prop :=
  ∀ (a b : ℝ) (indices : Finset ℕ) (span : ℕ → ℝ × ℝ),
    a ≤ b → OrderedIntervals a b indices span →
    ∃ (steps : ℕ) (times : Fin (steps + 1) → ℝ),
      Monotone times ∧ times 0 = a ∧ times (Fin.last steps) = b ∧
      ∃ slot : {i : ℕ // i ∈ indices ∧ (span i).1 < (span i).2} → Fin steps,
        Function.Injective slot ∧
        ∀ i, times (slot i).castSucc = (span i).1 ∧ times (slot i).succ = (span i).2

structure BoundedMartingaleOn {Ω : Type u} {m : MeasurableSpace Ω} {H : Type w}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (μ : Measure Ω) (F : Filtration ℝ m) (a b : ℝ) (x : ℝ → Ω → H) : Prop where
  stronglyMeasurable : ∀ t ∈ Icc a b, StronglyMeasurable[F t] (x t)
  integrable : ∀ t ∈ Icc a b, Integrable (x t) μ
  bounded : ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ K
  condExp_ae_eq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → μ[x t | F s] =ᵐ[μ] x s

def ConditionalRadialSplitStatement : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : Filtration ℝ m) (a b r : ℝ) (x : ℝ → Ω → H),
    a ≤ b → 0 < r → BoundedMartingaleOn μ F a b x →
    let terminal := fun ω => x b ω - x a ω
    let clipped := fun ω => radialClip r (terminal ω)
    let residual := fun ω => terminal ω - clipped ω
    let p := fun t => μ[clipped | F t]
    let z := fun t => μ[residual | F t]
    BoundedMartingaleOn μ F a b p ∧ BoundedMartingaleOn μ F a b z ∧
    (∀ t ∈ Icc a b, (∀ᵐ ω ∂μ, ‖p t ω‖ ≤ r) ∧
      (fun ω => x t ω - x a ω) =ᵐ[μ] fun ω => p t ω + z t ω) ∧
    z b =ᵐ[μ] residual ∧ MemLp residual 4 μ

noncomputable def radialPotential (r normSquared : ℝ) : ℝ := 1 - normSquared / (2 * r ^ 2)

def RadialExponentialStepStatement : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G : MeasurableSpace Ω) (r : ℝ) (x y : Ω → H),
    G ≤ m → 0 < r → StronglyMeasurable[G] x → Integrable y μ →
    (∀ᵐ ω ∂μ, ‖x ω‖ ≤ r ∧ ‖y ω‖ ≤ r) → μ[y | G] =ᵐ[μ] x →
    μ[(fun ω => radialPotential r (‖y ω‖ ^ 2) *
      Real.exp ((Real.log 3 / 4) * (‖y ω - x ω‖ ^ 2 / r ^ 2))) | G]
      ≤ᵐ[μ] fun ω => radialPotential r (‖x ω‖ ^ 2)

def listSquares {Ω : Type u} {H : Type w} [NormedAddCommGroup H]
    (indices : Finset ℕ) (span : ℕ → ℝ × ℝ) (x : ℝ → Ω → H) (ω : Ω) : ℝ :=
  ∑ i ∈ indices, ‖x (span i).2 ω - x (span i).1 ω‖ ^ 2

def FixedListExponentialStatement : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : Filtration ℝ m) (a b r : ℝ) (x : ℝ → Ω → H)
    (indices : Finset ℕ) (span : ℕ → ℝ × ℝ),
    a ≤ b → 0 < r → BoundedMartingaleOn μ F a b x →
    (∀ t ∈ Icc a b, ∀ᵐ ω ∂μ, ‖x t ω‖ ≤ r) → OrderedIntervals a b indices span →
    let f := fun ω => Real.exp ((Real.log 3 / 4) * (listSquares indices span x ω / r ^ 2))
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ 2

def ConditionalEnergyIncrementStatement : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G F' : MeasurableSpace Ω) (Y : Ω → H),
    G ≤ F' → F' ≤ m → MemLp Y 2 μ →
    (∫ ω, ‖μ[Y | F'] ω - μ[Y | G] ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖μ[Y | F'] ω‖ ^ 2 ∂μ) - (∫ ω, ‖μ[Y | G] ω‖ ^ 2 ∂μ)

def ListResidualEnergyStatement : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : Filtration ℝ m) (a b : ℝ) (Y : Ω → H)
    (indices : Finset ℕ) (span : ℕ → ℝ × ℝ),
    a ≤ b → MemLp Y 2 μ → OrderedIntervals a b indices span →
    let squares := listSquares indices span (fun t => μ[Y | F t])
    Integrable squares μ ∧ (∫ ω, squares ω ∂μ) ≤ ∫ ω, ‖Y ω‖ ^ 2 ∂μ

def HilbertQuarticTaylorStatement : Prop :=
  ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x d : H),
    ‖x‖ ^ 4 + 4 * ‖x‖ ^ 2 * inner ℝ x d + ‖d‖ ^ 4 / 3 ≤ ‖x + d‖ ^ 4

def ConditionalQuarticIncrementStatement : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (G F' : MeasurableSpace Ω) (Y : Ω → H),
    G ≤ F' → F' ≤ m → MemLp Y 4 μ →
    (∫ ω, ‖μ[Y | F'] ω - μ[Y | G] ω‖ ^ 4 ∂μ) ≤
      3 * ((∫ ω, ‖μ[Y | F'] ω‖ ^ 4 ∂μ) - (∫ ω, ‖μ[Y | G] ω‖ ^ 4 ∂μ))

def HilbertFourthListStatement : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : Filtration ℝ m) (a b : ℝ) (Y : Ω → H)
    (indices : Finset ℕ) (span : ℕ → ℝ × ℝ),
    a ≤ b → MemLp Y 4 μ → OrderedIntervals a b indices span →
    (∑ i ∈ indices, ∫ ω, ‖μ[Y | F (span i).2] ω - μ[Y | F (span i).1] ω‖ ^ 4 ∂μ) ≤
      3 * ∫ ω, ‖Y ω‖ ^ 4 ∂μ

def FixedListQuarticStatement : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : Filtration ℝ m) (a b r : ℝ) (x : ℝ → Ω → H)
    (indices : Finset ℕ) (span : ℕ → ℝ × ℝ),
    a ≤ b → 0 < r → BoundedMartingaleOn μ F a b x → OrderedIntervals a b indices span →
    let Y := fun ω => (x b ω - x a ω) - radialClip r (x b ω - x a ω)
    (∑ i ∈ indices, ∫ ω,
      positivePart (‖x (span i).2 ω - x (span i).1 ω‖ ^ 2 - 16 * r ^ 2) ^ 2 ∂μ) ≤
      48 * ∫ ω, ‖Y ω‖ ^ 4 ∂μ

structure IntervalListFamily (Θ : Type v) [MeasurableSpace Θ] (a b : ℝ) where
  indices : Θ → Finset ℕ
  span : Θ → ℕ → ℝ × ℝ
  measurablePresence : ∀ i : ℕ, MeasurableSet {θ | i ∈ indices θ}
  measurableSpan : ∀ i : ℕ, Measurable fun θ => span θ i
  ordered : ∀ θ, OrderedIntervals a b (indices θ) (span θ)

structure ListEvaluations {Θ : Type v} [MeasurableSpace Θ] {Ω : Type u} [MeasurableSpace Ω]
    {H : Type w} [NormedAddCommGroup H] {a b : ℝ}
    (μ : Measure Ω) (lists : IntervalListFamily Θ a b) (x : ℝ → Ω → H) where
  left : ℕ → Θ × Ω → H
  right : ℕ → Θ × Ω → H
  measurableLeft : ∀ i, StronglyMeasurable (left i)
  measurableRight : ∀ i, StronglyMeasurable (right i)
  left_ae_eq : ∀ θ i, i ∈ lists.indices θ →
    (fun ω => left i (θ, ω)) =ᵐ[μ] x (lists.span θ i).1
  right_ae_eq : ∀ θ i, i ∈ lists.indices θ →
    (fun ω => right i (θ, ω)) =ᵐ[μ] x (lists.span θ i).2

def evaluatedSquares {Θ : Type v} [MeasurableSpace Θ] {Ω : Type u} [MeasurableSpace Ω]
    {H : Type w} [NormedAddCommGroup H] {a b : ℝ} {μ : Measure Ω}
    {lists : IntervalListFamily Θ a b} {x : ℝ → Ω → H}
    (values : ListEvaluations μ lists x) (p : Θ × Ω) : ℝ :=
  ∑ i ∈ lists.indices p.1, ‖values.right i p - values.left i p‖ ^ 2

def EvaluatedSquaresStatement : Prop :=
  ∀ {Θ : Type v} [MeasurableSpace Θ] {Ω : Type u} [MeasurableSpace Ω]
    {H : Type w} [NormedAddCommGroup H] {a b : ℝ} (μ : Measure Ω)
    (lists : IntervalListFamily Θ a b) (x : ℝ → Ω → H)
    (values : ListEvaluations μ lists x),
    Measurable (evaluatedSquares values) ∧
    ∀ θ, (fun ω => evaluatedSquares values (θ, ω)) =ᵐ[μ]
      listSquares (lists.indices θ) (lists.span θ) x

def AveragedExponentialStatement : Prop :=
  ∀ {Θ : Type v} [MeasurableSpace Θ] {Ω : Type u} [MeasurableSpace Ω]
    (ρ : Measure Θ) [IsProbabilityMeasure ρ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Θ × Ω → ℝ) (rate bound : ℝ),
    Measurable f → (∀ p, 0 ≤ f p) → 0 < rate →
    (∀ θ, Integrable (fun ω => Real.exp (rate * f (θ, ω))) μ ∧
      (∫ ω, Real.exp (rate * f (θ, ω)) ∂μ) ≤ bound) →
    (∀ᵐ ω ∂μ, Integrable (fun θ => f (θ, ω)) ρ) ∧
    Integrable (fun ω => Real.exp (rate * ∫ θ, f (θ, ω) ∂ρ)) μ ∧
    (∫ ω, Real.exp (rate * ∫ θ, f (θ, ω) ∂ρ) ∂μ) ≤ bound

def AveragedListExcessStatement : Prop :=
  ∀ {Θ : Type v} [MeasurableSpace Θ] {Ω : Type u} [m : MeasurableSpace Ω]
    (ρ : Measure Θ) [IsProbabilityMeasure ρ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : Filtration ℝ m) (a b r : ℝ) (x : ℝ → Ω → H),
    a ≤ b → 0 < r → BoundedMartingaleOn μ F a b x →
    let Y := fun ω => x b ω - x a ω
    let C := fun ω => radialClip r (Y ω)
    let Z := fun ω => Y ω - C ω
    ∀ (lists : IntervalListFamily Θ a b) (values : ListEvaluations μ lists x),
      ListEvaluations μ lists (fun t => μ[C | F t]) →
      ListEvaluations μ lists (fun t => μ[Z | F t]) →
      ∀ d ε : ℝ, 0 < d → 0 < ε →
        μ.real {ω | (8 / Real.log 3) * r ^ 2 * (1 + d) + 2 * ε <
          ∫ θ, evaluatedSquares values (θ, ω) ∂ρ} ≤
          2 * Real.exp (-d) + (∫ ω, ‖Z ω‖ ^ 2 ∂μ) / ε

def RightMeshEvaluationStatement : Prop :=
  ∀ {Θ : Type v} [MeasurableSpace Θ] {Ω : Type u} [MeasurableSpace Ω]
    {H : Type w} [NormedAddCommGroup H] (a b : ℝ) (x : ℝ → Ω → H)
    (level : Θ → ℝ),
    a ≤ b → Measurable level → (∀ θ, level θ ∈ Icc a b) →
    (∀ t ∈ Icc a b, StronglyMeasurable (x t)) →
    (∀ t ∈ Icc a b, ∀ ω, Filter.Tendsto (fun s => x s ω) (𝓝[Icc t b] t) (𝓝 (x t ω))) →
    StronglyMeasurable (fun p : Θ × Ω => x (level p.1) p.2)

end SKPortable
