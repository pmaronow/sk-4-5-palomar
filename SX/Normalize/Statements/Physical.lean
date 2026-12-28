module
public import SX.Normalize.Interface

@[expose] public section

open MeasureTheory Set SKUpper
namespace SKSharp

def NormRankTransportStatement : Prop :=
  ∀ D : Trial,
    (∀ w : ℝ, freeQuantile D w = totalQuantile D.profile.val (D.s+w)) ∧
    Measurable (freeQuantile D) ∧
    (freeRanks D.s).map (freeQuantile D) = freeMeasure D ∧
    (WeakClock D → VarianceClockMassTransport D →
      (∀ p, freeMeasure D {p} = 0) ∧
      ∀ p : Level, Paper.parisiCDF (imageProfile D) (varianceMap D p) = cdf D p)

def NormPhysicalMeanStatement : Prop :=
  ∀ (D : Trial) (p : Level),
    Integrable (selfOverlap D p) (physicalLaw D) ∧
    realMean D D.profile p = (∫ z, selfOverlap D p z ∂physicalLaw D) ∧
    (∫ z, selfOverlap D p z ∂physicalLaw D) = expectedSelfOverlap D p

def NormClockAlgebraStatement : Prop :=
  ∀ c α p u g y v : ℝ, 0 < c + α → v = (c*p + α*u)/(c+α) →
    v - (p + α/(c+α)*(g-p)) = α/(c+α)*(u-g) ∧
    y - v - c/(c+α)*(g-p) = y - g - α/(c+α)*(u-g)

def NormClockComparisonStatement : Prop :=
  ∀ D : Trial, WeakClock D → ∀ p : Level,
    let r := blend D * (extendedMean D p - expectedSelfOverlap D p)
    (varianceMap D p : ℝ) - clock D D.profile p = r ∧
    scalarDisplacement D (varianceMap D p) - nearClockMismatch D p =
      imageGamma D (varianceMap D p) - expectedSelfOverlap D p - r

def NormCutRowStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D),
    let Q := Heat.CompactRow.ofTrial D hm ht hc
    oldTime D = 1-D.ρ ∧ hardStart D.N = radius D.N ^ 2 ∧
    pressureBudget D.N = radius D.N ^ 4 ∧
    Q.alpha = incidentVariance D ∧ Q.scalarRate = scalarSpeed D ∧
    Q.fieldRate = fieldSpeed D.β D.ρ ∧ Q.levelClock = varianceMap D ∧
    (∀ p : Level, Q.center p = extendedMean D p) ∧
    ∀ p ∈ freeSupport D,
      (varianceMap D p : ℝ) = clock D D.profile p ∧
      Q.center p = expectedSelfOverlap D p ∧
      scalarDisplacement D (varianceMap D p) - nearClockMismatch D p =
        imageGamma D (varianceMap D p) - expectedSelfOverlap D p

end SKSharp
