module
public import SKUpper.Definitions.Profile

@[expose] public section
noncomputable section
namespace SKUpper

def OrdinaryContactStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 1 < D.β → 0 < D.ρ → Ordinary D →
    (∀ q ∈ freeSupport D, expectedSelfOverlap D q = (q : ℝ)) ∧
    (1 : Level) ∉ freeSupport D

end SKUpper
