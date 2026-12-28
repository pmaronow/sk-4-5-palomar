module
public import SKUpper.Statements.I.AffineVarianceConcavityParts

@[expose] public section
noncomputable section

open Set

namespace SKUpper

def AffineVarianceConcavityStatement : Prop :=
  ∀ {N J K : ℕ}, 0 < N → ∀ G : GaussianVarianceGrid N J K,
    ConcaveOn ℝ (Icc G.left G.right) (fun θ => G.root θ / (N : ℝ))

end SKUpper
