module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.II.SupportTrace

@[expose] public section
noncomputable section
namespace SKUpper

def SupportTraceSlopeStatement : Prop :=
  SpinMomentsBracketsMeanEvolutionStatement →
  ∀ D : Trial, MomentTrial D → ∀ q ∈ freeSupport D,
    0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 4 * (q : ℝ) ∧
    meanHessianSquare D q ≤ 4 / clockMass D.N D.β D.ρ

def SupportTraceMatrixStatement : Prop :=
  SpinMomentsBracketsMatrixOrderStatement →
  ∀ D : Trial, MomentTrial D → ∀ q ∈ freeSupport D,
    meanHessianSquare D q ≤ 4 / clockMass D.N D.β D.ρ →
    meanHessianCovariance D q ≤ 4 / (clockMass D.N D.β D.ρ * cdf D q) ∧
    meanCovarianceSquare D q ≤ 4 / (clockMass D.N D.β D.ρ * cdf D q ^ 2)

end SKUpper
