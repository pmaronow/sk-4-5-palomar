module
public import SKUpper.Definitions.Profile

@[expose] public section
noncomputable section
namespace SKUpper

def FixedTrialEndpointsStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 1 < D.β →
    fieldFunctional D.N D.β 0 D.s D.profile.val = completedMoment D.N D.β D.s ∧
    fieldFunctional D.N D.β 1 D.s D.profile.val =
      Paper.parisiPDEFunctional D.β 0 D.profile.val

end SKUpper
