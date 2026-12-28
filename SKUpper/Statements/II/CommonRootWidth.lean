module
public import SKUpper.Statements.II.CommonRootWidthParts

@[expose] public section
noncomputable section

namespace SKUpper

def CommonRootWidthStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ CΔ Ccmp Cscale k Cbudget : ℝ,
    1 ≤ CΔ ∧ 1 ≤ Ccmp ∧ 0 < Cscale ∧ 0 ≤ k ∧ 0 < Cbudget ∧
    ∃ N₀ : ℕ, ∀ (D : Trial) (K : Constants D.β), D.β = β →
    ∀ tag : TrialClass, SectionFive D K tag →
      let Δ := comparisonWidth D tag CΔ CΔ
      let eligible := tag = .ordinary ∧ N₀ ≤ D.N ∧ D.s = scheduledFloor D.N β ∧
        hardStart D.N / 2 ≤ D.ρ
      (D.N : ℝ)⁻¹ ≤ Δ ∧ RootWidthComparison D Δ Ccmp ∧
      (eligible → Δ ≤ Cscale * logSize D.N ^ k *
        (D.s + baseDefect D.N β D.ρ ^ (1 / 5 : ℝ) + (D.N : ℝ)⁻¹)) ∧
      (tag = .middle →
        (D.N : ℝ) ^ (-(6 / 5 : ℝ)) ≤ D.s ∧
        (Cbudget ≤ K.defectFactor →
          uninflatedWidth D ≤ Cscale * middleDefectBudget D K ^ (1 / 5 : ℝ))) ∧
      (tag ≠ .ordinary ∨ eligible → Δ ^ 2 / D.s ≤ Cscale * logSize D.N ^ k)

end SKUpper
