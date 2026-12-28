module
public import SKUpper.Definitions.Local.III.Column

@[expose] public section
open MeasureTheory
namespace SKUpper

def PrivateColumnEndpointStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    1 ∉ freeSupport D ∧ (D.profile.val : Measure Level) {1} = 0

end SKUpper
