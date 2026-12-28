module
public import SKUpper.Native.PhysicalDictionary

@[expose] public section
noncomputable section
open MeasureTheory QuantitativePaper
namespace SKUpper

def ShiftedRestartSpinContinuityStatement : Prop :=
  ∀ (D : Trial), 0 < D.ρ →
    ∀ (z : VectorDisorderBrownianSample D.N) (σ : Configuration D.N),
      Continuous (fun q : Level => restartSpinWeight D q z σ)

def JointRestartCovarianceStatement : Prop :=
  ∀ (D : Trial), 0 < D.ρ → ∀ i j : Fin D.N,
    Measurable (fun z : Level × Sample D => spinCovariance D z.1 z.2.1 i j)

end SKUpper
