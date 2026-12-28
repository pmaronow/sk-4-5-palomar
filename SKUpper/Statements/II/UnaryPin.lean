module
public import SKUpper.Definitions.Local.II.PinTests
public import SKUpper.Definitions.Observables

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SKUpper

def UnaryPinStatement : Prop :=
  ∀ β : ℝ, 1 < β →
  ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β →
    2 ≤ D.N → SectionFive D K tag →
  (∀ q : Level, ∀ᵐ z ∂(replicaLaw D q),
    centeredPairClip D q z.2.1 z.2.2 =
      clip (endpointWidth D.N) (centeredOverlap D q z) - clipMean D q) ∧
  (∀ᵐ z ∂physicalLaw D, projectedClip D 0 z = 0) ∧ clipMean D 0 = 0 ∧
  ∀ i : ℕ,
  let ν := (freeMeasure D).restrict (cdfBand D i)
  ∀ f : Level → ℝ, MemLp f 2 ν →
    let bound := pinScale D (bandValue D.s i) C k * Real.sqrt (∫ q, (f q)^2 ∂ν)
    Real.sqrt (∫ z, (∫ q, f q * centeredSelf D q z ∂ν)^2 ∂physicalLaw D) ≤ bound ∧
    Real.sqrt (∫ z, (∫ q, f q * projectedClip D q z ∂ν)^2 ∂physicalLaw D) ≤ bound ∧
    ∀ fBound : ℝ, 0 ≤ fBound → (∀ᵐ q ∂ν, |f q| ≤ fBound) →
    let boundedPrice := Real.sqrt 2 * C * (logSize D.N)^k * fBound /
      Real.sqrt (clockMass D.N D.β D.ρ)
    Real.sqrt (∫ z, (∫ q, f q * centeredSelf D q z ∂ν)^2 ∂physicalLaw D) ≤ boundedPrice ∧
    Real.sqrt (∫ z, (∫ q, f q * projectedClip D q z ∂ν)^2 ∂physicalLaw D) ≤ boundedPrice

end SKUpper
