module
public import SKUpper.Statements.Closure
public import SKUpper.Definitions.Response
public import SKUpper.Native.Interpolation
public import SKUpper.Native.Moments
public import SKUpper.Native.Scalar
public import FRSB.JetMomentContinuity
public import FRSB.OptimalDiffusion
public import SKUpper.Native.Cavity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

def FractionalEndpointStatement : Prop := ∀ D : Trial,
  fieldFunctional D.N D.β 0 D.s D.profile.val = completedMoment D.N D.β D.s

def ScalarEndpointStatement : Prop := ∀ D : Trial,
  fieldFunctional D.N D.β 1 D.s D.profile.val = Paper.parisiPDEFunctional D.β 0 D.profile.val

def DerivativeDictionaryStatement : Prop := ∀ D : Trial, D.ρ ∈ Ioo 0 1 →
  HasDerivAt (fun r => fieldFunctional D.N D.β r D.s D.profile.val) (D.β^2/4*defect D) D.ρ

def ClosedContinuityStatement : Prop := ∀ D : Trial,
  ContinuousOn (fun r => fieldFunctional D.N D.β r D.s D.profile.val) (Icc 0 1)

def FloorAttainmentStatement : Prop := ∀ D : Trial, ∃ μ : Profile D.s, Ordinary (atProfile D μ)

def EnergyUnitsStatement : Prop := ∀ D : Trial,
  D.β*QuantitativePaper.energyMeanDeficit D.N D.β = SKMeanBias.finiteBias D.N D.β ∧
  D.β*QuantitativePaper.energyComparisonError D.N D.β (D.β*D.s) =
    fieldMinimum D.N D.β 1 D.s - fieldMinimum D.N D.β 0 D.s

def BiasSignStatement : Prop := ∀ (β : ℝ), 1 < β → ∀ N : ℕ, 2 ≤ N → 0 ≤ SKMeanBias.finiteBias N β

def ClippingDictionaryStatement : Prop := ∀ β : ℝ, 1 < β → ∃ tilt₀ C, ScalarClipping β tilt₀ C

def completionShift (N : ℕ) (β ρ s : ℝ) := β^2*s*(1-ρ)/(4*(N:ℝ))

def CompletionDictionaryStatement : Prop := ∀ D : Trial,
  Integrable (fun g => Real.exp (D.s * SKMeanBias.logPartition D.N D.β g)) (SKMeanBias.couplingLaw D.N) ∧
  completedMoment D.N D.β D.s =
    Real.log (∫ g, Real.exp (D.s * SKMeanBias.logPartition D.N D.β g) ∂SKMeanBias.couplingLaw D.N)/
      ((D.N:ℝ)*D.s) + completionShift D.N D.β 0 D.s

def energyMoment (N : ℕ) (β tilt : ℝ) := if tilt = 0 then SKMeanBias.pressure N β / β
  else completedMoment N β (tilt/β) / β

def MidpointDictionaryStatement : Prop := ∀ (N : ℕ) (β tilt : ℝ), 0 < N → 1 < β →
  0 < tilt → 2*tilt ≤ β/2 →
    2*energyMoment N β tilt ≤ energyMoment N β 0 + energyMoment N β (2*tilt)

def FreeRankDictionaryStatement : Prop := ∀ D : Trial,
  (freeRanks D.s).map (freeQuantile D) = freeMeasure D ∧
  ∀ w ∈ Ioo 0 (1-D.s), (D.profile.val : Measure Level).real (Iio (freeQuantile D w)) ≤ D.s+w ∧
    D.s+w ≤ cdf D (freeQuantile D w)

def CanonicalPastStatement : Prop := ∀ D : Trial, 0 < D.ρ →
  ∀ q : Level, observedPast D q = brownianPast D q

def ContactDictionaryStatement : Prop := ∀ D : Trial, 0 < D.ρ → Ordinary D →
  (1:Level) ∉ freeSupport D ∧ ∀ q ∈ freeSupport D, expectedSelfOverlap D q = (q:ℝ) ∧
    ∀ z : Level, |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤ 2*|(z:ℝ)-q|

def DefectDictionaryStatement : Prop := ∀ D : Trial, 0 < D.ρ →
  defect D = thermalTrace D + 2*(∫ q, longitudinal D q ∂freeMeasure D) +
    integratedVariance D (freeMeasure D) + ∫ q, (expectedSelfOverlap D q - (q:ℝ))^2 ∂freeMeasure D

def TraceFloorDictionaryStatement : Prop := ∀ D : Trial, 0 < D.ρ → Ordinary D →
  thermalTrace D ≤ 1/(clockMass D.N D.β D.ρ*D.s)

def LongitudinalDictionaryStatement : Prop := ∀ D : Trial, 0 < D.ρ → Ordinary D →
  let M := clockMass D.N D.β D.ρ
  let t := 341*(1+max 0 (Real.log M))^2
  (∀ w ∈ Ioo 0 (1-D.s), longitudinal D (freeQuantile D w) ≤ t/(M*(D.s+w)^2)) ∧
  (∫ q, longitudinal D q ∂freeMeasure D) ≤ t/(M*D.s)

def ReferenceRootDictionaryStatement : Prop := ∀ β : ℝ, 1 < β → ∃ c r : ℝ,
  0 < c ∧ 0 < r ∧ r < 1 ∧ ∀ x ∈ Icc 0 r, c*x ≤ Paper.parisiCDF (FRSB.parisiMinimizer β 0) x

def CavityUnitsStatement : Prop := ∀ D : Trial, 2 ≤ D.N →
  incidentVariance D = QuantitativeFollowup.followupCavityAlpha (D.N-1) D.β D.ρ ∧
  scalarSpeed D = QuantitativeFollowup.followupCavityD (D.N-1) D.β D.ρ

def MultiplierDictionaryStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 0 < D.ρ →
    let d := scalarSpeed D
    let θ := Real.sqrt d
    let μ := imageProfile D
    let integrand := fun (p : ℝ) (ω : Paper.BrownianSample) =>
      (FRSB.D θ μ p ω) ^ 2 - 2 * Paper.parisiCDF μ p * (FRSB.C θ μ p ω) ^ 3
    let rate := fun p : ℝ => d ^ 2 * (∫ ω, integrand p ω ∂Paper.canonicalBrownianMeasure)
    (∀ p : Level,
      HasDerivWithinAt (imageGamma D) (imageMultiplier D p) (Icc 0 1) (p : ℝ)) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, Integrable (integrand p) Paper.canonicalBrownianMeasure) ∧
    IntervalIntegrable rate volume (0 : ℝ) 1 ∧
    (∀ x y : Level, x ≤ y →
      imageMultiplier D y - imageMultiplier D x = ∫ p in (x : ℝ)..(y : ℝ), rate p) ∧
    (∀ p : Level, (p : ℝ) < 1 →
      HasDerivWithinAt (imageMultiplier D) (rate p) (Ici (p : ℝ)) (p : ℝ)) ∧
    (ContinuousOn (Paper.parisiCDF μ) (Icc (0 : ℝ) 1) →
      ContinuousOn rate (Icc (0 : ℝ) 1) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1, HasDerivAt (imageMultiplier D) (rate p) p) ∧
      HasDerivWithinAt (imageMultiplier D) (rate 1) (Iic (1 : ℝ)) 1)
end SKUpper
