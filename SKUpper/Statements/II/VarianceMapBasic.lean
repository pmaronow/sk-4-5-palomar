module
public import SKUpper.Definitions.Physical

@[expose] public section
noncomputable section
open Set

namespace SKUpper

def VarianceMapExtensionStatement : Prop :=
  ∀ D : Trial, VarianceMapDomain D →
    Continuous (extendedMean D) ∧
    (∀ q : Level, extendedMean D q ∈ Icc (0 : ℝ) 1) ∧
    ∀ q ∈ freeSupport D, extendedMean D q = expectedSelfOverlap D q

end SKUpper
