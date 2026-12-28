module
public import SKUpper.Definitions.Physical

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def MomentTrial (D : Trial) : Prop :=
  2 ≤ D.N ∧ 1 < D.β ∧ 0 < D.ρ ∧
    ∀ q ∈ freeSupport D, ∀ z : Level,
      |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤ 4 * |(z : ℝ) - q|

def MomentComparison (D : Trial) (K Δ : ℝ) : Prop :=
  MomentTrial D ∧ (D.N : ℝ)⁻¹ ≤ Δ ∧
    ∀ q : Level, cdf D q ≤ K * ((q : ℝ) + Δ) ∧ (q : ℝ) ≤ K * (cdf D q + Δ)

def meanHessianSquare (D : Trial) (q : Level) : ℝ :=
  (∫ z, (spinHessian D q z.1 * spinHessian D q z.1).trace ∂physicalLaw D) / (D.N : ℝ)^2

def meanHessianCovariance (D : Trial) (q : Level) : ℝ :=
  (∫ z, (spinHessian D q z.1 * spinCovariance D q z.1).trace ∂physicalLaw D) / (D.N : ℝ)^2

def meanCovarianceSquare (D : Trial) (q : Level) : ℝ :=
  (∫ z, (spinCovariance D q z.1 * spinCovariance D q z.1).trace ∂physicalLaw D) / (D.N : ℝ)^2

def weightedPlantedScore (D : Trial) (f : Level → ℝ) (z : Sample D) : ℝ :=
  ∫ q, f q * (2 * spinScore D q z - expectedSelfOverlap D q) ∂freeMeasure D

end SKUpper
