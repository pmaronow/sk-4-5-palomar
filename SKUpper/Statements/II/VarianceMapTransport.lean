module
public import SKUpper.Definitions.Local.II.VarianceClock

@[expose] public section
noncomputable section

namespace SKUpper

def VarianceMapTransportStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    match tag with
    | .ordinary => varianceMap D = id
    | .hard | .middle => VarianceClockGeometry D ∧ VarianceClockMassTransport D

end SKUpper
