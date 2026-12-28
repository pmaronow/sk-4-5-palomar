module
public import SKUpper.Definitions.Profile

@[expose] public section
noncomputable section
open Set
namespace SKUpper

def OrdinaryAttainmentStatement : Prop :=
  ∀ (N : ℕ) (β ρ s : ℝ), 2 ≤ N → 1 < β → ρ ∈ Icc 0 1 → s ∈ Ioc 0 (1/2) →
    ∃ D : Trial, D.N = N ∧ D.β = β ∧ D.ρ = ρ ∧ D.s = s ∧ Ordinary D

end SKUpper
