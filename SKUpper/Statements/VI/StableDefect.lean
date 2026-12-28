module
public import SKUpper.Definitions.Local.VI.StableScope

@[expose] public section
namespace SKUpper

def StableDefectStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ D : Trial, N₀ ≤ D.N → D.β = β → StableOrdinary D →
      1 + rootWidthTerm β D.profile.val / D.s ≤
        C * logSize D.N ^ C * D.ρ ^ (-(1/5 : ℝ)) *
          (1 + defectRatio D ^ (1/5 : ℝ)) ∧
      defectRatio D ≤ C * logSize D.N ^ C * (1 + defectRatio D ^ (1/5 : ℝ)) ∧
      D.ρ * defect D ≤ C * logSize D.N ^ C * pressureBudget D.N

end SKUpper
