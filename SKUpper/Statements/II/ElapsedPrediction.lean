module
public import SKUpper.Definitions.Local.II.Elapsed

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def ElapsedPredictionStatement : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a b : Level),
    a < b → X.IsCompatible a →
  ∀ V, X.Direction V →
  ∀ lo hi : ℝ, lo < hi →
    let f := X.spinDot V
    ∀ᵐ ω ∂(X.law : Measure Ω),
      X.project a a (X.hellinger a b f lo hi) ω ≤
        Real.exp (-elapsedClock D a b * (hi - lo)^2 / 8) * X.hellinger a a f lo hi ω

end SKUpper
