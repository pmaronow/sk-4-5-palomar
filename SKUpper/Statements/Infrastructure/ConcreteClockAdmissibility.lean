module
public import SKUpper.Definitions.Receiving

@[expose] public section

namespace SKUpper

def ConcreteClockAdmissibilityStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), 2 ≤ D.N → SectionFive D K tag →
    (∀ ζ, AdmissibleRow (twoProbeRow D ζ)) ∧
    (∀ θ, AdmissibleRow (columnRow D θ))

end SKUpper
