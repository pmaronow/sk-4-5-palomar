module
public import SKUpper.Definitions.Local.VI.StableScope

@[expose] public section
open Set

namespace SKUpper

def OrdinaryRankMajorantStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ D : Trial, D.β = β → StableOrdinary D → ∀ w ∈ Ioo 0 (1 - D.s),
      D.s + w ≤ cdf D (freeQuantile D w) ∧
      (freeQuantile D w : ℝ) ≤ C * (D.s + w + rootWidthTerm β D.profile.val)

end SKUpper
