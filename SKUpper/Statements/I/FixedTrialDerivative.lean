module
public import SKUpper.Definitions.Profile

@[expose] public section
noncomputable section

open Set

namespace SKUpper

def FixedTrialDerivativeStatement : Prop :=
  ∀ D : Trial,
    ContinuousOn (fun r => fieldFunctional D.N D.β r D.s D.profile.val) (Icc 0 1) ∧
    MonotoneOn (fun r => fieldFunctional D.N D.β r D.s D.profile.val) (Icc 0 1) ∧
    (D.ρ ∈ Ioo 0 1 →
      HasDerivAt (fun r => fieldFunctional D.N D.β r D.s D.profile.val)
        (D.β ^ 2 / 4 * defect D) D.ρ)

end SKUpper
