module
public import SKUpper.Statements.II.RestartInnovationParts

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper Set
open scoped ENNReal NNReal
namespace SKUpper

def RestartPredictableCompensatorV2Statement : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a : Level),
    a < 1 → X.IsCompatible a → ∀ E, X.Event E →
    let μ := (X.law : Measure Ω).completion
    let W := X.innovation a
    ∀ (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))),
      (∀ q, F q = X.past a (max a q)) → StronglyAdapted F W →
      (∀ q r : Level, a ≤ q → q ≤ r →
        HasLaw (fun ω => W r ω - W q ω)
          (fieldIncrementLaw D.N ((r : ℝ).toNNReal - (q : ℝ).toNNReal)) μ ∧
        Indep (MeasurableSpace.comap (fun ω => W r ω - W q ω) inferInstance) (F q) μ) →
      ∀ (p : Level → Ω → ℝ),
        (∀ q : Level, a ≤ q → p q =ᵐ[(X.law : Measure Ω)] X.project a q (X.eventIndicator E)) →
        (∀ᵐ ω ∂(X.law : Measure Ω), Continuous (fun q => p q ω)) → Martingale p F μ →
        ∃ ζ : Level → Ω → Field D.N,
          IsStronglyPredictable F ζ ∧
          MemLp (α := Level × NullMeasurableSpace Ω (X.law : Measure Ω))
            (Function.uncurry ζ) 2 ((elapsedMeasure a 1).prod μ) ∧
          Martingale (fun q ω => (p q ω)^2 -
            ∫ r in (a : ℝ)..(max a q : Level),
              ‖ζ (projIcc 0 1 zero_le_one r) ω‖^2) F μ ∧
          ∀ i : Fin D.N,
            Martingale (fun q ω => p q ω * W q ω i -
              ∫ r in (a : ℝ)..(max a q : Level),
                ζ (projIcc 0 1 zero_le_one r) ω i) F μ

end SKUpper
