module
public import SKUpper.Statements.II.RestartInnovationParts

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped NNReal ENNReal Topology

namespace SKUpper

def RestartInnovationAdaptedLawV2Statement : Prop :=
  ∀ (D : Trial), 0 < D.ρ → ∀ (Ω : Type) [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level), X.IsCompatible a →
    ∃ F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))),
      (∀ q, F q = X.past a (max a q)) ∧ StronglyAdapted F (X.innovation a) ∧
      ∀ q r : Level, a ≤ q → q ≤ r →
        HasLaw (fun ω => X.innovation a r ω - X.innovation a q ω)
          (fieldIncrementLaw D.N ((r : ℝ).toNNReal - (q : ℝ).toNNReal))
          (X.law : Measure Ω).completion

def RestartInnovationCompletedPastIndependenceV2Statement : Prop :=
  ∀ (D : Trial), 0 < D.ρ → ∀ (Ω : Type) [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level), X.IsCompatible a →
    ∀ q r : Level, a ≤ q → q ≤ r →
      Indep (MeasurableSpace.comap (fun ω => X.innovation a r ω - X.innovation a q ω) inferInstance)
        (X.past a q) (X.law : Measure Ω).completion

def RestartInnovationBrownianDataV2Statement : Prop :=
  ∀ (D : Trial), 0 < D.ρ → ∀ (Ω : Type) [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level), X.IsCompatible a →
    ∃ F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))),
      (∀ q, F q = X.past a (max a q)) ∧ StronglyAdapted F (X.innovation a) ∧
      ∀ q r : Level, a ≤ q → q ≤ r →
        HasLaw (fun ω => X.innovation a r ω - X.innovation a q ω)
          (fieldIncrementLaw D.N ((r : ℝ).toNNReal - (q : ℝ).toNNReal))
          (X.law : Measure Ω).completion ∧
        Indep (MeasurableSpace.comap (fun ω => X.innovation a r ω - X.innovation a q ω) inferInstance)
          (F q) (X.law : Measure Ω).completion

def RestartInnovationConstantFiniteEventV2Statement : Prop :=
  RestartInnovationBrownianDataV2Statement →
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ → ((D.profile.val : Measure Level).support).Finite →
  ∀ (Ω : Type) [MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a b : Level),
    a < b → X.IsCompatible a → ∀ selected : Configuration D.N → Bool,
    let E : Ω → Configuration D.N → Bool := fun _ => selected
    ∃ p ζ, X.HasEventInnovation a E p ζ ∧ X.HasStrictFutureScore a b E p ζ

end SKUpper
