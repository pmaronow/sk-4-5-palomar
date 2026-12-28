module
public import SKUpper.Definitions.Local.I.TrialGaussianGrid

@[expose] public section
noncomputable section

open Set

namespace SKUpper

def FixedTrialFiniteGridRepresentationStatement : Prop :=
  ∀ (D : Trial) (j : ℕ),
    ∃ (G : GaussianVarianceGrid D.N (Fintype.card (TrialGridCoordinate D j)) (trialGridBlocks j))
      (e : TrialGridCoordinate D j ≃ Fin (Fintype.card (TrialGridCoordinate D j))),
      G.left = 0 ∧ G.right = 1 ∧ G.mass = trialGridMass D j ∧
      (∀ k : TrialGridCoordinate D j,
        (G.block (e k)).val = trialGridBlock D j k ∧
        G.character (e k) = trialGridCharacter D j k ∧
        ∀ r : ℝ, G.varianceAt r (e k) = trialGridVariance D j r k) ∧
      ∀ r ∈ Icc (0 : ℝ) 1,
        fieldFunctional D.N D.β r D.s (trialGridProfile D j) =
          G.root r / (D.N : ℝ) - r * trialGridCompensator D j

end SKUpper
