module
public import SKUpper.Definitions.Local.VI.StableRestarts
public import SKUpper.Native.PhysicalDictionary

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativeFollowup
open scoped Topology

namespace SKUpper

def StableTraceEndpointFixedCovarianceRangeStatement : Prop :=
  ∀ D : Trial, ∀ h : StableOrdinary D,
    let ht := stableTimeRange D h
    let R := stableRestRow D ht
    let B := stableCenteredRest D ht
    let P := stableRestLaw D ht
    freeMeasure D {(1 : Level)} = 0 ∧
    (∀ ω : stableRestSample D, stableRestSquare D ht 0 ω = 0) ∧
    StronglyMeasurable B ∧ MemLp B 2 P ∧
    (∀ᵐ ω ∂P, B ω ∈ stableTransportSpace D) ∧
    ∀ v : Lp ℝ 2 (freeMeasure D),
      cavityRestCovarianceFull R D.profile.val D.s v ∈ stableTransportSpace D

def StableTraceCovarianceTraceStatement : Prop :=
  ∀ D : Trial, ∀ h : StableOrdinary D,
    let ht := stableTimeRange D h
    let R := stableRestRow D ht
    let P := stableRestLaw D ht
    let B := stableCenteredRest D ht
    let J := stableResponse D ht
    let V := stableRestVariance D ht
    let restCovariance := cavityRestCovarianceFull R D.profile.val D.s
    let quadratic := fun ω => inner ℝ (stableCompression D (B ω)) (J (stableCompression D (B ω)))
    IsPositiveTraceClass restCovariance ∧ HasFinitePositiveTrace.{0,0} restCovariance V ∧
    V = ∫ q, ProbabilityTheory.variance (stableRestSquare D ht q) P ∂freeMeasure D ∧
    V = (∫ ω, ‖B ω‖^2 ∂P) ∧ V ∈ Icc (0 : ℝ) 1 ∧
    Integrable quadratic P ∧ stableResponseTrace D ht = (∫ ω, quadratic ω ∂P) ∧
    (∀ (ι : Type) [Countable ι] (b : HilbertBasis ι ℝ (stableTransportSpace D)),
      HasSum (fun i => inner ℝ
        (J (cavityRestCovariance R D.profile.val D.s (b i))) (b i)) (stableResponseTrace D ht))

def stableFutureIntegrand (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (r z : Level) (ω : Paper.BrownianSample × stableRestSample D) : ℝ :=
  (stableScalarStrictSquare D r z ω.1 - stableGamma D z) *
    (stableRestSquare D ht z ω.2 - stableRestStrictSquare D ht r z ω.2)

def stableFuturePenalty (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1) : ℝ :=
  futureSquare D (Paper.canonicalBrownianMeasure.prod (stableRestLaw D ht))
    (stableFutureIntegrand D ht)

def StableTraceStrictFuturePenaltyStatement : Prop :=
  ∀ D : Trial, ∀ h : StableOrdinary D,
    let ht := stableTimeRange D h
    let R := stableRestRow D ht
    let P := Paper.canonicalBrownianMeasure.prod (stableRestLaw D ht)
    let ξ := fun (r : Level) ω =>
      ∫ z in Ioi r, stableFutureIntegrand D ht r z ω ∂freeMeasure D
    (∀ ω, ξ 0 ω = 0) ∧
    (∀ r : Level, Integrable (fun ω => (ξ r ω)^2) P) ∧
    Integrable (fun r : Level => ∫ ω, (ξ r ω)^2 ∂P) (freeMeasure D) ∧
    (∀ r : Level, cavityResidualPenaltyAt (stableScalarBeta D) R D.profile.val D.s r =
      (∫ ω, (ξ r ω)^2 ∂P)) ∧
    stableTracePenalty D ht = stableFuturePenalty D ht ∧
    0 ≤ stableFuturePenalty D ht ∧
    -(incidentVariance D / 2) * stableFuturePenalty D ht ≤ 0

def stablePhysicalThermal (D : Trial) : ℝ :=
  thermalTrace D + 2 * (∫ q, longitudinal D q ∂freeMeasure D)

def StableTraceStableTraceBudgetStatement : Prop :=
  (∀ D : Trial, ∀ h : StableOrdinary D,
    let ht := stableTimeRange D h
    let V := integratedVariance D (freeMeasure D)
    let G := stableCubic D ht
    let W := stableRestWeights D ht
    let α := incidentVariance D
    let d := stableScalarSpeed D
    let n := stableRestSize D
    stableSiteVariance D ht ∈ Icc (0 : ℝ) (1/4) ∧
    V = stableSiteVariance D ht / (D.N : ℝ) + (n : ℝ) / (D.N : ℝ) *
      (α / d * stableResponseTrace D ht - α / 2 * stableFuturePenalty D ht +
        α * stableSignedResponse D ht + stableTaylorRemainder D ht) ∧
    |stableSignedResponse D ht| ≤ W.1 + 24 * W.2 ∧
    |stableTaylorRemainder D ht| ≤ followupCavityCppTaylorCubicConstant D.β * G ∧
    stableRestVariance D ht ≤ V + 720 * D.β^2 * Real.exp (21 * D.β^2) * G + 1 / (4 * (n : ℝ)^2) ∧
    0 ≤ responseFactor D * (1 + D.ρ / 4) ∧
    responseFactor D * (1 + D.ρ / 4) ≤ 1 - 3 * D.ρ / 4 ∧
    defect D = V + stablePhysicalThermal D) ∧
  (∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ D : Trial, N₀ ≤ D.N → D.β = β → ∀ h : StableOrdinary D,
      let ht := stableTimeRange D h
      let Ω := rootWidthTerm β D.profile.val
      (D.N : ℝ)⁻¹ ≤ D.s ∧
      (1 + uninflatedWidth D / D.s ≤ C * (1 + Ω / D.s)) ∧
      stableResponseTrace D ht ≤ (1 + D.ρ / 4) * stableRestVariance D ht ∧
      D.ρ * stablePhysicalThermal D ≤ C * logSize D.N ^ 2 / ((D.N : ℝ) * D.s) ∧
      D.ρ * integratedVariance D (freeMeasure D) ≤ C * (D.N : ℝ)⁻¹ +
        C * logSize D.N ^ C * ((1 + Ω / D.s) / ((D.N : ℝ) * D.ρ))) ∧
  (∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ D : Trial, N₀ ≤ D.N → D.β = β → StableOrdinary D →
      D.ρ * defect D ≤ C * (D.N : ℝ)⁻¹ + C * logSize D.N ^ C *
        (((D.N : ℝ) * D.s)⁻¹ +
          (1 + rootWidthTerm β D.profile.val / D.s) / ((D.N : ℝ) * D.ρ)))

end SKUpper
