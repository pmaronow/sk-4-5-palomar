module
public import SKUpper.Definitions.Local.II.MomentData
public import SKUpper.Definitions.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def restrictedMeanDiameter (D : Trial) (η : Measure Level) : ℝ :=
  (essSup (expectedSelfOverlap D) η) - (essInf (expectedSelfOverlap D) η)

def RestrictedVarianceStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧
    ∀ D : Trial, D.β = β → MomentTrial D →
    integratedVariance D 0 = 0 ∧
      ∀ (j : ℕ) (η : Measure Level), η ≤ (freeMeasure D).restrict (cdfBand D j) →
        0 < η.real univ →
        let a₀ := η.real univ
        let mass := clockMass D.N D.β D.ρ * bandValue D.s j
        let noise := min a₀ ((1 + max 0 (Real.log (a₀ * mass))) / mass)
        noise ≤ C * logSize D.N ^ C / mass ∧
        integratedVariance D η ≤ C *
          (noise + (restrictedMeanDiameter D η / mass) ^ (2 / 3 : ℝ) * a₀ ^ (1 / 3 : ℝ))

end SKUpper
