module
public import SKUpper.Definitions.Local.II.MomentWindows
public import SKUpper.Definitions.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def FixedOrderedWindowComparisonsStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 1 < D.β → 0 < D.ρ →
    ∀ (q : Level) (left right : ProbabilityMeasure Level),
    (∀ w ∈ (left : Measure Level).support, w ≤ q) →
    (∀ w ∈ (right : Measure Level).support, q ≤ w) →
    ∀ᵐ z ∂physicalLaw D,
      windowMean D left - expectedSelfOverlap D q + projectedWindowScore D q left z ≤
        centeredSelf D q z ∧
      centeredSelf D q z ≤
        windowMean D right - expectedSelfOverlap D q + projectedWindowScore D q right z

def ProjectedWindowEnergyStatement : Prop :=
  ∀ D : Trial, MomentTrial D → ∀ (q : Level) (π : Measure Level) (v r : ℝ),
    IsProbabilityMeasure π → 0 < v → 0 < r →
    π ≤ ENNReal.ofReal (1 / r) • freeMeasure D →
    (∀ᵐ w : Level ∂π, v ≤ cdf D w) →
    MemLp (projectedWindowScore D q π) 2 (physicalLaw D) ∧
    (∫ z, (projectedWindowScore D q π z)^2 ∂physicalLaw D) ≤
      16 / (clockMass D.N D.β D.ρ * v * r)

def RestrictedWindowRanksStatement : Prop :=
  ∀ (D : Trial) (j : ℕ) (η : Measure Level), η ≤ (freeMeasure D).restrict (cdfBand D j) →
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ η.real univ →
    let π := windowLaw η a b
    IsProbabilityMeasure π ∧
    π ≤ ENNReal.ofReal (1 / (b - a)) • freeMeasure D ∧
    (∀ᵐ w : Level ∂π, bandValue D.s j ≤ cdf D w) ∧
    ∀ u : ℝ, 0 < u → u < η.real univ →
      (u ≤ a → ∀ w ∈ π.support, restrictedQuantile η u ≤ w) ∧
      (b ≤ u → ∀ w ∈ π.support, w ≤ restrictedQuantile η u)

def RestrictedWindowsStatement : Prop :=
  ∀ (D : Trial) (j : ℕ) (η : Measure Level), MomentTrial D →
    η ≤ (freeMeasure D).restrict (cdfBand D j) →
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ η.real univ →
    let π := windowLaw η a b
    IsProbabilityMeasure π ∧
    π ≤ ENNReal.ofReal (1 / (b - a)) • freeMeasure D ∧
    ∃ f : Level → ℝ, Measurable f ∧
      π = (freeMeasure D).withDensity (fun w => ENNReal.ofReal (f w)) ∧
      (∀ᵐ w ∂freeMeasure D, f w ∈ Icc 0 (1 / (b - a))) ∧
      ∀ u : ℝ, 0 < u → u < η.real univ →
        let q := restrictedQuantile η u
        MemLp (projectedWindowScore D q π) 2 (physicalLaw D) ∧
        (∫ z, (projectedWindowScore D q π z)^2 ∂physicalLaw D) ≤
          16 / (clockMass D.N D.β D.ρ * bandValue D.s j * (b - a)) ∧
        (u ≤ a → ∀ᵐ z ∂physicalLaw D, centeredSelf D q z ≤
          windowMean D π - expectedSelfOverlap D q + projectedWindowScore D q π z) ∧
        (b ≤ u → ∀ᵐ z ∂physicalLaw D,
          windowMean D π - expectedSelfOverlap D q + projectedWindowScore D q π z ≤
            centeredSelf D q z)

end SKUpper
