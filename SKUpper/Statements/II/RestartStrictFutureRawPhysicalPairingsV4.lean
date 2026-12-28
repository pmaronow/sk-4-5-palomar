module
public import SKUpper.Statements.II.RestartInnovationParts
public import SKUpper.Statements.II.MarkedLimitParts

@[expose] public section
noncomputable section

open MeasureTheory Set QuantitativePaper
open scoped ENNReal NNReal

namespace SKUpper

def RestartStrictFutureRawPhysicalPairingsV4Statement : Prop :=
  MarkedLimitShiftedStartingStateStatement →
  RestartInnovationRestartLimitStatement →
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a b : Level),
      a < b → X.IsCompatible a → ∀ E, X.Event E → ∀ p ζ,
        X.HasEventInnovation a E p ζ →
        ∀ (C : Level × Ω → Field D.N) (J : Level × Level × Ω → Field D.N),
          Measurable C → Measurable J → (∀ u, ‖C u‖ ≤ 2) → (∀ u, ‖J u‖ ≤ 2) →
          (∀ z, a ≤ z → ∀ i, (fun ω => C (z, ω) i) =ᵐ[(X.law : Measure Ω)]
            X.eventCovariance a z E i) →
          (∀ z r, a ≤ z → z < r → ∀ i, (fun ω => J (z, r, ω) i) =ᵐ[(X.law : Measure Ω)]
            X.project a z (X.eventCovariance a r E i)) →
        let P := (X.law : Measure Ω).completion
        let T := (elapsedMeasure a b).prod P
        ∀ (i : Fin D.N) s A, a ≤ s → s ≤ b → MeasurableSet[X.past a s] A →
          (∫ x in A, (X.innovation a b x i - X.innovation a s x i) * X.eventIndicator E x ∂P) =
            ∫ u in Ioc s b ×ˢ A, (Real.sqrt (clockMass D.N D.β D.ρ) •
              (cdf D u.1 • C u + ∫ r in Ioi u.1, J (u.1, r, u.2) ∂freeMeasure D)) i ∂T

end SKUpper
