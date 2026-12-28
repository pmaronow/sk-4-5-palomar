module
public import SKUpper.Statements.II.RestartInnovationFiniteEventV2
public import SKUpper.Statements.II.MarkedLimitParts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped NNReal ENNReal Topology

namespace SKUpper

structure RestartConstantEventBrownianOn {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))) :
    Prop where
  filtration_eq : ∀ q, F q = X.past a (max a q)
  adapted : StronglyAdapted F (X.innovation a)
  increments : ∀ s t : Level, a ≤ s → s ≤ t →
    HasLaw (fun ω => X.innovation a t ω - X.innovation a s ω)
      (fieldIncrementLaw D.N ((t : ℝ).toNNReal - (s : ℝ).toNNReal))
      (X.law : Measure Ω).completion ∧
    Indep (MeasurableSpace.comap (fun ω => X.innovation a t ω - X.innovation a s ω) inferInstance)
      (F s) (X.law : Measure Ω).completion

structure RestartConstantEventCandidateOn {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level)
    (E : Ω → Configuration D.N → Bool)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (p : Level → Ω → ℝ) (ζ : Level → Ω → Field D.N) : Prop where
  probability : ∀ q, a ≤ q → p q =ᵐ[(X.law : Measure Ω)] X.project a q (X.eventIndicator E)
  continuous : ∀ᵐ ω ∂(X.law : Measure Ω), Continuous (fun q => p q ω)
  event_memLp : MemLp (X.eventIndicator E) 2 (X.law : Measure Ω).completion
  martingale : Martingale p F (X.law : Measure Ω).completion
  predictable : IsStronglyPredictable F ζ
  coefficient_memLp : MemLp (α := Level × NullMeasurableSpace Ω (X.law : Measure Ω))
    (Function.uncurry ζ) 2 ((elapsedMeasure a 1).prod (X.law : Measure Ω).completion)
  strictFuture : X.HasStrictFutureScore a 1 E p ζ

def RestartInnovationConstantCandidateV3Statement : Prop :=
  MarkedLimitShiftedStartingStateStatement →
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ → ((D.profile.val : Measure Level).support).Finite →
  ∀ (Ω : Type) [MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a : Level),
    a < 1 → X.IsCompatible a → ∀ (selected : Configuration D.N → Bool)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))),
    RestartConstantEventBrownianOn X a F →
    ∃ p ζ, RestartConstantEventCandidateOn X a (fun _ => selected) F p ζ

def RestartInnovationConstantSquareV3Statement : Prop :=
  MarkedLimitShiftedStartingStateStatement →
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ → ((D.profile.val : Measure Level).support).Finite →
  ∀ (Ω : Type) [MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a : Level),
    a < 1 → X.IsCompatible a → ∀ (selected : Configuration D.N → Bool)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (p : Level → Ω → ℝ) (ζ : Level → Ω → Field D.N),
    RestartConstantEventBrownianOn X a F →
    RestartConstantEventCandidateOn X a (fun _ => selected) F p ζ →
    ∀ s t : Level, a ≤ s → s ≤ t →
    ∀ A : Set (NullMeasurableSpace Ω (X.law : Measure Ω)), MeasurableSet[F s] A →
      (∫ ω in A, (p t ω)^2 - (p s ω)^2 ∂(X.law : Measure Ω).completion) =
        ∫ z in Ioc s t ×ˢ A, ‖ζ z.1 z.2‖^2 ∂(elapsedMeasure a 1).prod (X.law : Measure Ω).completion

def RestartInnovationConstantTerminalMixedV3Statement : Prop :=
  MarkedLimitShiftedStartingStateStatement →
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ → ((D.profile.val : Measure Level).support).Finite →
  ∀ (Ω : Type) [MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a : Level),
    a < 1 → X.IsCompatible a → ∀ (selected : Configuration D.N → Bool)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (p : Level → Ω → ℝ) (ζ : Level → Ω → Field D.N),
    RestartConstantEventBrownianOn X a F →
    RestartConstantEventCandidateOn X a (fun _ => selected) F p ζ →
    ∀ s t : Level, a ≤ s → s ≤ t →
    ∀ A : Set (NullMeasurableSpace Ω (X.law : Measure Ω)), MeasurableSet[F s] A → ∀ i : Fin D.N,
      (∫ ω in A, (X.innovation a t ω i - X.innovation a s ω i) *
        X.eventIndicator (fun _ => selected) ω ∂(X.law : Measure Ω).completion) =
        ∫ z in Ioc s t ×ˢ A, ζ z.1 z.2 i ∂(elapsedMeasure a 1).prod (X.law : Measure Ω).completion

end SKUpper
