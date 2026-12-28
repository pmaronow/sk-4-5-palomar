module
public import SX.Mid.Statements.Trial

@[expose] public section

open Filter SKUpper

namespace SKSharp
noncomputable section

def MidMomentStatement : Prop :=
  ∀ (D : Trial) (Δ a R : ℝ), MomentTrial D → (D.N : ℝ)⁻¹ ≤ Δ →
    RootWidthComparison D Δ a → a ≤ R → MomentComparison D R Δ

def MidInflationStatement : Prop :=
  ∀ (D : Trial) (d C : ℝ), 1 ≤ d → 1 ≤ C → MidBudgetData D C →
    comparisonWidth D .middle d d ≤
      d * C * logSize D.N ^ d * clockMass D.N D.β D.ρ ^ (-(2/15:ℝ))

def MidEnvelopeStatement : Prop :=
  ∀ C d a t k : ℝ, 1 ≤ C → 1 ≤ d → 1 ≤ a → 0 < t → 0 ≤ k →
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, a ≤ R ∧ ∀ L : ℝ, 1 ≤ L →
      C ≤ R*L^R ∧ t*L^k ≤ R*L^R ∧ d*C*L^d ≤ R*L^R

structure MidComparisonData (D : Trial) (R Δ : ℝ) : Prop where
  defect : paddedDefect D ≤ R * logSize D.N ^ R * clockMass D.N D.β D.ρ ^ (-(2/3:ℝ))
  moment : MomentComparison D R Δ
  floor : Δ^2/D.s ≤ R * logSize D.N ^ R
  width : Δ ≤ R * logSize D.N ^ R * clockMass D.N D.β D.ρ ^ (-(2/15:ℝ))

def MidComparisonStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ (K : Constants β) (C : ℝ), 1 ≤ C →
    ∃ d R₀ : ℝ, 1 ≤ d ∧ 1 ≤ R₀ ∧ ∀ R ≥ R₀,
      ∀ (D : Trial) (hDB : D.β = β), SectionFive D (hDB.symm ▸ K) .middle →
        MomentTrial D → MidBudgetData D C →
        MidComparisonData D R (comparisonWidth D .middle d d)

def MidPreparedTrialStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β,
    ∃ Creg C d R₀ : ℝ, 0 < Creg ∧ 1 ≤ C ∧ 1 ≤ d ∧ 1 ≤ R₀ ∧
      ∀ᶠ n : ℕ in atTop, ∀ D : Trial, D.N = n → ∀ hDB : D.β = β,
        SectionFive D (hDB.symm ▸ K) .middle → UpperFlank.lateNativeTime D →
        MidNativeData D K.far Creg C ∧
          ∀ R ≥ R₀, MidComparisonData D R (comparisonWidth D .middle d d)

end
end SKSharp
