module
public import SKUpper.Definitions.Local.II.VarianceClock

@[expose] public section
noncomputable section

namespace SKUpper

def VarianceMapTransportTrialInputsStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    match tag with
    | .ordinary => VarianceMapDomain D ∧ ∀ q ∈ freeSupport D, expectedSelfOverlap D q = (q : ℝ)
    | .hard | .middle => VarianceClockSupport D ∧ ∀ q : Level, freeMeasure D {q} = 0

def VarianceMapTransportAnchorExtensionStatement : Prop :=
  (∀ D : Trial, VarianceClockSupport D → VarianceClockGeometry D) ∧
  (∀ D : Trial, VarianceMapDomain D →
    (∀ q ∈ freeSupport D, expectedSelfOverlap D q = (q : ℝ)) → varianceMap D = id)

def VarianceMapTransportWholeProfileTransportStatement : Prop :=
  ∀ D : Trial, VarianceClockGeometry D →
    (∀ q : Level, freeMeasure D {q} = 0) → VarianceClockMassTransport D

end SKUpper
