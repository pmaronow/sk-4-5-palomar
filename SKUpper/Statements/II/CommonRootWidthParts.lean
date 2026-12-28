module
public import SKUpper.Definitions.Local.II.VarianceClock

@[expose] public section
noncomputable section
open Set

namespace SKUpper

def RightCDFComparisonOn (m : ℝ → ℝ) (Δ C : ℝ) : Prop :=
  ∀ p ∈ Icc (0 : ℝ) 1, m p ≤ C * (p + Δ) ∧ p ≤ C * (m p + Δ)

def RootWidthComparison (D : Trial) (Δ C : ℝ) : Prop :=
  RightCDFComparisonOn (cdf D) Δ C ∧ RightCDFComparisonOn (imageCDF D) Δ C ∧
  ∀ q ∈ freeSupport D, expectedSelfOverlap D q ≤ 4 * C * (cdf D q + Δ)

def CommonRootWidthReferenceStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 1 ≤ C ∧
    ∀ μ : Paper.ParisiMeasure,
      RightCDFComparisonOn (Paper.parisiCDF μ) (rootWidthTerm β μ) C

def CommonRootWidthScalesStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ CΔ Cscale k Cbudget : ℝ,
    1 ≤ CΔ ∧ 0 < Cscale ∧ 0 ≤ k ∧ 0 < Cbudget ∧
    ∃ N₀ : ℕ, ∀ (D : Trial) (K : Constants D.β), D.β = β →
    ∀ tag : TrialClass, SectionFive D K tag →
      let Δ := comparisonWidth D tag CΔ CΔ
      let eligible := tag = .ordinary ∧ N₀ ≤ D.N ∧ D.s = scheduledFloor D.N β ∧
        hardStart D.N / 2 ≤ D.ρ
      (D.N : ℝ)⁻¹ ≤ Δ ∧
      rootWidthTerm β D.profile.val ≤ Δ ∧ rootWidthTerm β (imageProfile D) ≤ Δ ∧
      (eligible → Δ ≤ Cscale * logSize D.N ^ k *
        (D.s + baseDefect D.N β D.ρ ^ (1 / 5 : ℝ) + (D.N : ℝ)⁻¹)) ∧
      (tag = .middle →
        (D.N : ℝ) ^ (-(6 / 5 : ℝ)) ≤ D.s ∧
        (Cbudget ≤ K.defectFactor →
          uninflatedWidth D ≤ Cscale * middleDefectBudget D K ^ (1 / 5 : ℝ))) ∧
      (tag ≠ .ordinary ∨ eligible → Δ ^ 2 / D.s ≤ Cscale * logSize D.N ^ k)

def CommonRootWidthMeanSupportStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ q ∈ freeSupport D, expectedSelfOverlap D q ≤ 4 * (q : ℝ)

end SKUpper
