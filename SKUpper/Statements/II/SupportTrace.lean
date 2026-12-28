module
public import SKUpper.Definitions.Local.II.MomentData

@[expose] public section
noncomputable section
namespace SKUpper

def SupportTraceStatement : Prop :=
  ∀ D : Trial, MomentTrial D → ∀ q ∈ freeSupport D,
    (∀ z : Level, |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤ 4 * |(z : ℝ) - q|) ∧
    0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 4 * (q : ℝ) ∧
    meanHessianSquare D q ≤ 4 / clockMass D.N D.β D.ρ ∧
    meanHessianCovariance D q ≤ 4 / (clockMass D.N D.β D.ρ * cdf D q) ∧
    meanCovarianceSquare D q ≤ 4 / (clockMass D.N D.β D.ρ * cdf D q ^ 2)

end SKUpper
