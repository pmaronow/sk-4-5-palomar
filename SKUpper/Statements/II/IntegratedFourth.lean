module
public import SKUpper.Definitions.Local.II.TailData
public import SKUpper.Definitions.Geometry

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def IntegratedFourthBandStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∃ Cβ : ℝ, 0 < Cβ ∧ ∀ K : ℝ, 1 ≤ K →
    ∃ C : ℝ, 0 < C ∧
      ∀ D : Trial, D.β = β → ∀ Δ : ℝ, MomentComparison D K Δ →
        ∀ (test : MomentTest) (j : ℕ),
          let v := bandValue D.s j
          (∫ q in cdfBand D j, momentPower D q test 4 ∂freeMeasure D) ≤
            C * logSize D.N ^ C * ((v + Δ) * (1 + Δ / v) + v) /
              clockMass D.N D.β D.ρ + Cβ * (D.N : ℝ)^(-6 : ℤ)

def IntegratedFourthFullStatement : Prop :=
  ∀ (β K Cₕ : ℝ), 0 < β → 1 ≤ K → 0 < Cₕ → ∃ C : ℝ, 0 < C ∧
    ∀ D : Trial, D.β = β → ∀ Δ : ℝ, MomentComparison D K Δ →
      Δ^2 / D.s ≤ Cₕ * logSize D.N ^ Cₕ → ∀ test : MomentTest,
        (∫ q, momentPower D q test 4 ∂freeMeasure D) ≤
          C * logSize D.N ^ C / clockMass D.N D.β D.ρ

def IntegratedFourthCreationStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 0 < D.ρ → ∀ (test : MomentTest) (j : ℕ) (i : ℕ), i = 1 ∨ i = 2 →
    let ν := (freeMeasure D).restrict (cdfBand D j)
    (∫ q, momentPower D q test 3 ^ ((i : ℝ) / 3) ∂ν) ≤
      ν.real Set.univ ^ (1 - (i : ℝ) / 3) *
        (∫ q, momentPower D q test 3 ∂ν) ^ ((i : ℝ) / 3)

def IntegratedFourthOrdinaryWidthStatement : Prop :=
  ∀ (β CΔ : ℝ), 1 < β → 1 ≤ CΔ → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β), D.β = β → SectionFive D K .ordinary →
      (D.N : ℝ)⁻¹ ≤ D.s → ∀ v : ℝ, D.s ≤ v →
        1 + comparisonWidth D .ordinary CΔ CΔ / v ≤
          C * logSize D.N ^ C * (1 + rootWidthTerm D.β D.profile.val / v)

def IntegratedFourthStatement : Prop :=
  IntegratedFourthBandStatement ∧ IntegratedFourthFullStatement ∧
    IntegratedFourthCreationStatement ∧ IntegratedFourthOrdinaryWidthStatement

end SKUpper
