module
public import SKUpper.Definitions.Profile

@[expose] public section
noncomputable section

open Set

namespace SKUpper

def FixedTrialSecantStatement : Prop :=
  ∀ D : Trial,
    ConcaveOn ℝ (Icc 0 1) (fun r => fieldFunctional D.N D.β r D.s D.profile.val) ∧
    (0 < D.ρ → ∀ r ∈ Icc D.ρ 1,
      fieldFunctional D.N D.β r D.s D.profile.val -
        fieldFunctional D.N D.β D.ρ D.s D.profile.val ≤
      (r - D.ρ) * (D.β ^ 2 / 4 * defect D))

end SKUpper
