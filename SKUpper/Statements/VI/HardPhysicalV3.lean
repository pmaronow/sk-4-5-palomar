module
public import SKUpper.Assemblies.VI.HardSweepV2
public import SKUpper.Statements.V.NestedIntervalsPartsV2
public import SKUpper.Statements.IV.BandCutsV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SKUpper

def HardSweepFamilyOnV3 (D : Trial) (K : Constants D.β) (μ : Profile D.s)
    (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ) : Prop :=
  ∀ i ∈ I, HardSweepBandFactsOnV2 D μ K i (B i)

def HardNestedBandProducerV3Statement : Prop :=
  ∀ (_cutter : SKPortable.EndWindowCutterStatement)
    (_windows : SKPortable.RankWindowLawStatement)
    (β : ℝ) (K : Constants β) (cutC cutP : ℝ), 1 < β → 0 < cutC → 0 ≤ cutP →
    cutC ≤ K.rootFactor → 2*K.lagFraction < K.guardFraction*K.rootFactor →
    ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (hβ : β = D.β) (μ : Profile D.s) (i : ℕ)
        (analytic : Geometry.BandCutAnalyticInput D (hβ ▸ K) i)
        (_hρ : 0 < D.ρ) [NullSingletonClass (freeMeasure D)] (prior : Option Overlay),
        let K' : Constants D.β := hβ ▸ K
        let cuts := Geometry.buildTrialBandCuts D K' i false analytic
        N₀ ≤ D.N → NestedIntervalsCallV2 D μ K' i cuts cutC cutP →
        NestedIntervalsSavedOnV2 D μ i cuts prior → Continuous (fun q : Level => cdf D q) →
        ∃ B : HardBandDataV2 D μ,
          B.cuts = cuts ∧ B.priorOverlay = prior ∧
          B.maskPayment = integratedVariance D (cutOmitted D cuts) ∧
          HardBandGeometryOnV2 D K' μ i B ∧
          HardGeometryScaleDomain K' D.N D.ρ ∧
          HardHierarchyBounds D i B.hierarchy B.input B.firstPayment B.hierarchyPayment C p ∧
          HardSweepBandFactsOnV2 D μ K' i B ∧
          VariancePaidOn D (retainedIncreasing D μ B.cuts) B.hierarchy.charged
            B.hierarchy.paidPieces B.hierarchyPayment

structure HardPhysicalMomentsOnV3 (D : Trial) (C : ℝ) : Prop where
  varianceIntegrable : Integrable (varianceIntegrand D) (freeMeasure D)
  thermalIntegrable : Integrable (thermalSquare D) (freeMeasure D)
  mismatchIntegrable : Integrable (hardMismatch D) (freeMeasure D)
  defect_eq : defect D = integratedVariance D (freeMeasure D) +
    (∫ q, thermalSquare D q ∂freeMeasure D) + (∫ q, hardMismatch D q ∂freeMeasure D)
  thermal : D.ρ * (∫ q, thermalSquare D q ∂freeMeasure D) ≤
    C * logSize D.N^C * (D.ρ / (clockMass D.N D.β D.ρ * D.s))
  mismatch : D.ρ * (∫ q, hardMismatch D q ∂freeMeasure D) ≤ D.ρ * (hardRadius D.N D.ρ)^2
  cdfImage : ∀ q : Level, Paper.parisiCDF (imageProfile D) (varianceMap D q) = cdf D q
  meanSlope : ∀ p q : Level, p ∈ freeSupport D → q ∈ freeSupport D →
    |expectedSelfOverlap D p - expectedSelfOverlap D q| ≤ 4 * |(p : ℝ) - (q : ℝ)|

structure HardPhysicalBandLedgerOnV3 (D : Trial) (K : Constants D.β) (μ : Profile D.s)
    (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ) (C : ℝ) : Prop where
  scales : HardGeometryScaleDomain K D.N D.ρ
  bands : ∀ i, i ∈ I ↔ bandValue D.s i ≤ 1
  bandCount : (I.card : ℝ) ≤ C * logSize D.N
  bandDecomposition : freeMeasure D = ∑ i ∈ I, (freeMeasure D).restrict (cdfBand D i)
  payments : ∀ i ∈ I, HardBandPaymentsOnV2 D K μ i (B i) C
  paid : ∑ i ∈ I, D.ρ * ((B i).maskPayment + (B i).firstPayment + (B i).hierarchyPayment) ≤
    C * logSize D.N^C * (D.ρ * varianceBudget D.N D.β D.ρ +
      D.ρ / (clockMass D.N D.β D.ρ * endpointWidth D.N) + D.ρ / (clockMass D.N D.β D.ρ * D.s))
  cdfContinuous : Continuous (fun q : Level => cdf D q)
  atomless : ∀ q : Level, (freeMeasure D) {q} = 0
  sweep : HardSweepFamilyOnV3 D K μ I B

def HardPhysicalReceiptsV3Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ cutoff : ℝ, 0 < cutoff →
    ∃ K : Constants β, K.cutoff = cutoff ∧ ∃ Cgeom : ℝ, 1 ≤ Cgeom ∧
      ∃ W : HardComparisonWidthV2,
        ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ j ∈ doublingNodes (hardStart N) (middleStart N cutoff),
          ∀ (D : Trial) (hβ : D.β = β), HardNode N β cutoff j D →
            ∃ (μ : Profile D.s) (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ),
              SectionFive D (hβ.symm ▸ K) .hard ∧ HardTrialAgainst D μ ∧
              HardPhysicalMomentsOnV3 D Cgeom ∧
              HardPhysicalBandLedgerOnV3 D (hβ.symm ▸ K) μ I B Cgeom ∧
              HardComparisonWidthOnV2 D I B W

def HardSignedPricePhysicalVarianceOnceV3Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ cutoff : ℝ, 0 < cutoff →
    ∃ K : Constants β, K.cutoff = cutoff ∧ ∃ Cgeom : ℝ, 1 ≤ Cgeom ∧
      ∃ W : HardComparisonWidthV2,
        ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ j ∈ doublingNodes (hardStart N) (middleStart N cutoff),
          ∀ (D : Trial) (hβ : D.β = β), HardNode N β cutoff j D →
            ∃ (μ : Profile D.s) (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ),
              HardPhysicalVarianceOnV2 D (hβ.symm ▸ K) μ I B Cgeom ∧
              HardComparisonWidthOnV2 D I B W ∧ HardSweepFamilyOnV3 D (hβ.symm ▸ K) μ I B

end SKUpper
