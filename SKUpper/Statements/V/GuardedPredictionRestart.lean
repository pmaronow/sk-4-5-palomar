module
public import SKUpper.Definitions.Local.II.Elapsed

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def GuardedPredictionPhysicalRestartStatement : Prop :=
  ∀ (D : Trial) (a : Level), 2 ≤ D.N → 0 < D.ρ →
    let raw : MeasurableSpace (Sample D) := inferInstance
    let P : @Measure (Sample D) raw := physicalLaw D
    let Ω := NullMeasurableSpace (Sample D) P
    let instΩ : MeasurableSpace Ω := NullMeasurableSpace.instMeasurableSpace (μ := P)
    let completed := @Measure.completion (Sample D) raw P
    ∃ X : @ElapsedExperiment D Ω instΩ,
      (X.law : @Measure Ω instΩ) = completed ∧ X.sample = (fun ω => ω) ∧
      X.entry = augmentedPast P (observedPast D) a ∧ X.IsCompatible a ∧
      ∀ b : Level, a ≤ b → X.past a b = augmentedPast P (observedPast D) b

end SKUpper
