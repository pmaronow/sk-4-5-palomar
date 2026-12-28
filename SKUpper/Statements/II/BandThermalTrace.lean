module
public import SKUpper.Statements.II.TwoChildResidual

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def BandThermalTraceIdentityStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 0 < D.ρ →
    longitudinal D 0 = 0 ∧
    ∀ q : Level, physicalThermalSquare D q =
      meanCovarianceSquare D q + 2 * longitudinal D q

def BandThermalTraceStatement : Prop :=
  BandThermalTraceIdentityStatement ∧
  ∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧
    ∀ D : Trial, D.β = β → MomentTrial D →
      (∀ q ∈ freeSupport D,
        longitudinal D q + physicalThermalSquare D q ≤
          C * logSize D.N ^ C / (clockMass D.N D.β D.ρ * cdf D q ^ 2)) ∧
      ∀ v : ℝ, 0 < v →
        (∫ q in {q : Level | v ≤ cdf D q},
          longitudinal D q + physicalThermalSquare D q ∂freeMeasure D) ≤
          C * logSize D.N ^ C / (clockMass D.N D.β D.ρ * v)

end SKUpper
