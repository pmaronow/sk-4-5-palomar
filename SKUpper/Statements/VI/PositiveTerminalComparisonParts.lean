module
public import SKUpper.Definitions.Local.VI.Stable
public import SKUpper.Definitions.Physical

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativeFollowup QuantitativePaper
open scoped BigOperators

namespace SKUpper

def stablePhysicalCubic (D : Trial) (q : Level) : ℝ :=
  ∫ z, |QuantitativePaper.overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q|^3
    ∂replicaLaw D q

def PositiveTerminalComparisonTwoLeafTraceTransferStatement : Prop :=
  (∀ D : Trial, ∀ h : StableOrdinary D,
    let ht := stableTimeRange D h
    let R := stableCavityRow D ht
    let P := fun w q => cavityCubicPairMoment (R w) D.profile.val D.s q
    Measurable (fun wq : Level × Level => P wq.1 wq.2) ∧
    (∀ w : Level, Integrable (P w) (freeMeasure D)) ∧
    Integrable (stablePhysicalCubic D) (freeMeasure D) ∧
    (∀ q : Level, D.s ≤ cdf D q) ∧
    (∀ w : Level, (∫ q, P w q ∂freeMeasure D) ≤
      4 * Real.exp (21 * D.β^2) * (∫ q, stablePhysicalCubic D q ∂freeMeasure D) +
        32 * Real.exp (21 * D.β^2) * (D.N : ℝ)⁻¹^3) ∧
    stableCubic D ht = sSup (range (fun w : Level => ∫ q, P w q ∂freeMeasure D)) ∧
    stableCubic D ht ∈ Icc (0 : ℝ) 8) ∧
  (∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ D : Trial, N₀ ≤ D.N → D.β = β → ∀ h : StableOrdinary D,
      stableCubic D (stableTimeRange D h) ≤
        C * logSize D.N ^ C * (1 + rootWidthTerm β D.profile.val / D.s) /
          clockMass D.N β D.ρ + C * (D.N : ℝ)⁻¹^3)

def stableThreeLeafSquare (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) (w q : Level) : ℝ :=
  (∫ z, (cavitySpinDifferencePairing
      (Finset.univ.erase (Fin.last (stableRestSize D))) z.2 / (stableRestSize D : ℝ))^2
    ∂cavityThreeDescendantLaw (stableCavityRow D hρ w) D.profile.val D.s q) / 2

def PositiveTerminalComparisonThreeLeafDirectionTransferStatement : Prop :=
  (∀ D : Trial, ∀ h : StableOrdinary D,
    let ht := stableTimeRange D h
    let P := stableThreeLeafSquare D ht
    let A := foundationThermalTrace (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
    let j := foundationMeanCovariance (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
    Measurable (fun wq : Level × Level => P wq.1 wq.2) ∧
    (∀ w q : Level, P w q ≤ 8 * Real.exp (43 * D.β^2) *
      (A q + j q + (D.N : ℝ)⁻¹^2)) ∧
    (∀ q : Level, P 0 q =
      cavitySignedResponseCovarianceTraceMoment (stableRestRow D ht) D.profile.val D.s q +
      cavitySignedResponseCovarianceMoment (stableRestRow D ht) D.profile.val D.s Finset.univ q) ∧
    (∀ q : Level, stableGamma D q ∈ Icc 0 (min 1 (stableScalarSpeed D * (q : ℝ)))) ∧
    (stableRestWeights D ht).1 + (stableRestWeights D ht).2 =
      ∫ q, stableGamma D q * P 0 q ∂freeMeasure D) ∧
  (∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ D : Trial, N₀ ≤ D.N → D.β = β → ∀ h : StableOrdinary D,
      let ht := stableTimeRange D h
      let W := stableRestWeights D ht
      let M := clockMass D.N β D.ρ
      (∀ q ∈ freeSupport D, stableThreeLeafSquare D ht 0 q ≤
        C * logSize D.N ^ 2 / (M * cdf D q ^ 2) + C * (D.N : ℝ)⁻¹^2) ∧
      W.1 + W.2 + stableCubic D ht ≤
        C * logSize D.N ^ C * (1 + rootWidthTerm β D.profile.val / D.s) / M +
          C * (D.N : ℝ)⁻¹^2)

end SKUpper
