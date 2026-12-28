module
public import SKUpper.Statements.II.ScalarTransportUpper
public import SKUpper.Definitions.Local.II.VarianceClock

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace SKUpper

def ImageProfileExcessPositionalStatement : Prop :=
  ∀ (β : ℝ) (μ : Paper.ParisiMeasure), 0 < β →
    let forwardMean := fun r : ℝ =>
      HexagonPaper.scalarVarianceGamma (β ^ 2) μ (totalQuantile μ r : ℝ)
    Measurable forwardMean ∧ MonotoneOn forwardMean (Ioo 0 1) ∧
    (∀ r ∈ Ioo 0 1, forwardMean r ∈ Icc 0 1) ∧
    (∃ ν : Paper.ParisiMeasure, ∀ᵐ r ∂freeRanks 0, (totalQuantile ν r : ℝ) = forwardMean r) ∧
    Real.sqrt (∫ r, ((totalQuantile μ r : ℝ) - forwardMean r)^2 ∂freeRanks 0) ≤
      2 * Real.sqrt (scalarExcess β μ) / β

def ImageProfileExcessSpeedStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ D : Trial, D.β = β → 2 ≤ D.N →
    ∀ μ : Paper.ParisiMeasure,
      |scalarFunctional (scalarSpeed D) μ - scalarFunctional (β ^ 2) μ| ≤ C / D.N

def ImageProfileExcessTrialBudgetStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β), D.β = β →
      ∀ tag : TrialClass, SectionFive D K tag → tag ≠ .ordinary →
        let b := match tag with
          | .hard => hardRadius D.N D.ρ
          | _ => rampWeight D.N
        let E := scalarExcess β D.profile.val
        let Eimage := scalarExcess β (imageProfile D)
        (∀ᵐ r ∂freeRanks 0, totalQuantile (imageProfile D) r = varianceMap D (totalQuantile D.profile.val r)) ∧
        Real.sqrt (∫ r, ((totalQuantile (imageProfile D) r : ℝ) -
          (totalQuantile D.profile.val r : ℝ)) ^ 2 ∂freeRanks 0) ≤ b ∧
        Eimage ≤ E + β * Real.sqrt E * b + β ^ 2 / 4 * b ^ 2 ∧
        E + β * Real.sqrt E * b + β ^ 2 / 4 * b ^ 2 ≤ C * baseDefect D.N β D.ρ ∧
        (tag = .middle → C ≤ K.defectFactor →
          Eimage ≤ 2 * E + β ^ 2 / 2 * rampWeight D.N ^ 2 ∧
          2 * E + β ^ 2 / 2 * rampWeight D.N ^ 2 ≤ C * middleDefectBudget D K)

end SKUpper
