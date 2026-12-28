module
public import SKUpper.Definitions.Profile

@[expose] public section
noncomputable section
namespace SKUpper

def OrdinaryScalarExcessStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ D : Trial, D.β = β → N₀ ≤ D.N → D.s = scheduledFloor D.N β →
      0 < D.ρ → Ordinary D →
      scalarExcess β D.profile.val ≤ C * (paddedDefect D + D.s ^ 5) ∧
      (D.ρ = 1 →
        Paper.parisiPDEFunctional β 0 D.profile.val = fieldMinimum D.N β 1 D.s ∧
        scalarExcess β D.profile.val ≤ C * D.s ^ 5)

end SKUpper
