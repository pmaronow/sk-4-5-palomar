module
public import SKUpper.Definitions.Physical

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SKUpper

def OrdinaryShellVarianceSumStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ D : Trial, D.β = β → 2 ≤ D.N → 0 < D.ρ → Ordinary D →
      let M := clockMass D.N β D.ρ
      1 ≤ M →
      (∫ q : Level, variance (selfOverlap D q) (physicalLaw D) ∂freeMeasure D) ≤ C *
        ((1 + Real.log M) / (M * D.s) +
          M ^ (-(2 / 3 : ℝ)) *
            (1 + D.s ^ (-(1 / 3 : ℝ)) * rootWidthTerm β D.profile.val ^ (2 / 3 : ℝ)))

def OrdinaryShellThermalSplitStatement : Prop :=
  ∀ D : Trial, 0 < D.ρ → Ordinary D →
    let M := clockMass D.N D.β D.ρ
    1 ≤ M →
    defect D ≤ (∫ q : Level, variance (selfOverlap D q) (physicalLaw D) ∂freeMeasure D) +
      683 * (1 + Real.log M) ^ 2 / (M * D.s)

def OrdinaryShellRankSumStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ D : Trial, D.β = β → 2 ≤ D.N → 0 < D.ρ → Ordinary D →
      let M := clockMass D.N β D.ρ
      1 ≤ M →
      defect D ≤ C *
        ((1 + Real.log M) ^ 2 / (M * D.s) +
          M ^ (-(2 / 3 : ℝ)) *
            (1 + D.s ^ (-(1 / 3 : ℝ)) * rootWidthTerm β D.profile.val ^ (2 / 3 : ℝ)))

def OrdinaryShellYoungStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ D : Trial, D.β = β → N₀ ≤ D.N → D.s = scheduledFloor D.N β →
      0 < D.ρ → Ordinary D →
      let M := clockMass D.N β D.ρ
      1 ≤ M →
      paddedDefect D ≤ C * ((D.N : ℝ)⁻¹ ^ 2 + logSize D.N ^ 2 / (M * D.s) +
        baseDefect D.N β D.ρ + M ^ (-(10 / 13 : ℝ)) * D.s ^ (-(5 / 13 : ℝ)))

def OrdinaryShellWindowStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ D : Trial, D.β = β → N₀ ≤ D.N → D.s = scheduledFloor D.N β →
      hardStart D.N / 2 ≤ D.ρ → Ordinary D →
      paddedDefect D + scalarExcess β D.profile.val ≤
        C * (baseDefect D.N β D.ρ + D.s ^ 5) ∧
      paddedDefect D ≤ C * baseDefect D.N β D.ρ

def OrdinaryShellSmallClockStatement : Prop :=
  ∀ D : Trial, clockMass D.N D.β D.ρ < 1 → defect D ≤ 4

def OrdinaryShellStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ D : Trial, D.β = β → N₀ ≤ D.N → D.s = scheduledFloor D.N β →
      let M := clockMass D.N β D.ρ
      (0 < D.ρ → Ordinary D → 1 ≤ M →
        paddedDefect D ≤ C * ((D.N : ℝ)⁻¹ ^ 2 + logSize D.N ^ 2 / (M * D.s) +
          baseDefect D.N β D.ρ + M ^ (-(10 / 13 : ℝ)) * D.s ^ (-(5 / 13 : ℝ)))) ∧
      (M < 1 → defect D ≤ 4) ∧
      (hardStart D.N / 2 ≤ D.ρ → Ordinary D →
        paddedDefect D + scalarExcess β D.profile.val ≤ C * (baseDefect D.N β D.ρ + D.s ^ 5) ∧
        paddedDefect D ≤ C * baseDefect D.N β D.ρ)

end SKUpper
