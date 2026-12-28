module
public import SKUpper.Definitions.Local.II.EventInnovation

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped ENNReal NNReal Topology
namespace SKUpper

def RestartInnovationFiniteEventScoreStatement : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ → ((D.profile.val : Measure Level).support).Finite →
  ∀ (Ω : Type) [MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a b : Level),
    a < b → X.IsCompatible a → ∀ E, X.Event E →
    ∃ p ζ, X.HasEventInnovation a E p ζ ∧ X.HasStrictFutureScore a b E p ζ

def RestartInnovationRestartLimitStatement : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a b : Level),
    a < b → X.IsCompatible a →
    Indep (MeasurableSpace.comap (fun ω q => X.innovation a q ω) inferInstance)
      X.entry (X.law : Measure Ω) ∧
    ∀ (fixed : Set Level) (M : RetainedMesh fixed), NestedRightRounding M →
      a ∈ fixed → b ∈ fixed →
    ∀ E, X.Event E → ∀ q : Level, a ≤ q →
    ∀ rounded : Bool,
      Tendsto (fun n => ∫ ω,
        (X.restartedEventProbability (pinRoundedTrial D M n) rfl a
          (if rounded then M.round n q else q) E ω - X.project a q (X.eventIndicator E) ω)^2
        ∂(X.law : Measure Ω)) atTop (𝓝 0)

def RestartInnovationPredictableInnovationStatement : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a : Level),
    a < 1 → X.IsCompatible a → ∀ E, X.Event E →
    ∃ p ζ, X.HasEventInnovation a E p ζ

def RestartInnovationStrictFutureTailStatement : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a b : Level),
    a < b → X.IsCompatible a → ∀ E, X.Event E → ∀ p ζ,
      X.HasEventInnovation a E p ζ → X.HasStrictFutureScore a b E p ζ

end SKUpper
