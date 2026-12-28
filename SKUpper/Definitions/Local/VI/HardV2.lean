module
public import SKUpper.Definitions.Local.VI.Hard
public import SKUpper.Geometry.OverlayAssembly
public import SKUpper.Geometry.HardReceiving

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

structure HardBandDataV2 (D : Trial) (μ : Profile D.s) where
  hierarchy : Hierarchy
  physicalHull : hierarchy.cuts.physicalHull =
    occupiedHull hierarchy.cuts.ambient (fun q => (q : ℝ))
  priorOverlay : Option Overlay
  overlay : Option Overlay
  maskPayment : ℝ
  firstPayment : ℝ
  hierarchyPayment : ℝ

namespace HardBandDataV2

def cuts {D : Trial} {μ : Profile D.s} (B : HardBandDataV2 D μ) : CutData :=
  B.hierarchy.cuts

def rawInput {D : Trial} {μ : Profile D.s} (B : HardBandDataV2 D μ) : ExtractionInput :=
  Geometry.hardExtractionInputV2 D μ B.hierarchy B.overlay

def input {D : Trial} {μ : Profile D.s} (B : HardBandDataV2 D μ) : ExtractionInput :=
  Geometry.hardExtractionInputOnHullV2 D μ B.hierarchy B.physicalHull B.overlay

def test {D : Trial} {μ : Profile D.s} (B : HardBandDataV2 D μ) (precision : ℝ) :
    IndexedTest :=
  extractIndexedV2 D B.input precision

theorem test_eq_rankImage_test {D : Trial} {μ : Profile D.s} (B : HardBandDataV2 D μ)
    (precision : ℝ) : B.test precision = extractIndexedV2 D B.rawInput precision :=
  Geometry.hardExtractionInputOnHullV2_same_test D μ B.hierarchy B.physicalHull
    B.overlay precision

theorem zero_test {D : Trial} {μ : Profile D.s} (B : HardBandDataV2 D μ)
    (precision : ℝ) (h : B.input.measure = 0) :
    B.test precision = ⟨0, exteriorDepth D.N precision, B.overlay, []⟩ := by
  rw [test_eq_rankImage_test]
  exact Geometry.hardExtractionInputV2_zero D μ B.hierarchy B.overlay precision h

end HardBandDataV2

structure HardBandGeometryOnV2 (D : Trial) (K : Constants D.β) (μ : Profile D.s)
    (i : ℕ) (B : HardBandDataV2 D μ) : Prop where
  analytic : Geometry.BandCutAnalyticInput D K i
  timePositive : 0 < D.ρ
  atomless : ∀ q : Level, (freeMeasure D) {q} = 0
  cutter : SKPortable.EndWindowCutterStatement
  windows : SKPortable.RankWindowLawStatement
  cuts_eq : B.cuts = Geometry.buildTrialBandCuts D K i false analytic
  hierarchyOn : letI : NullSingletonClass (freeMeasure D) := ⟨atomless⟩
    Geometry.HardHierarchyCertificateV2 cutter windows D μ K i analytic timePositive
      B.hierarchy B.overlay B.rawInput
  traversal : HierarchyOn D μ B.hierarchy B.cuts
  cdfContinuous : Continuous (fun q : Level => cdf D q)
  ineligible : bandValue D.s i < bandScale D.N D.ρ →
    retainedIncreasing D μ B.cuts = 0 ∧ B.overlay = none
  zero_preserves_prior : bandScale D.N D.ρ ≤ bandValue D.s i →
    retainedIncreasing D μ B.cuts = 0 → B.overlay = B.priorOverlay
  priorCompatible : bandScale D.N D.ρ ≤ bandValue D.s i →
    retainedIncreasing D μ B.cuts = 0 →
    ∀ O, B.priorOverlay = some O →
      OverlayOnV2 D B.cuts (hierarchySources B.hierarchy) 0 0 O
  positive_completes :
    retainedIncreasing D μ B.cuts ≠ 0 →
    ∃ domain : IsIntervalPart (extractionOverlayDomain B.cuts (hierarchySources B.hierarchy)),
      B.overlay = some (buildExtractionOverlay D B.cuts 0 0 (hierarchySources B.hierarchy) domain) ∧
      ∀ J ∈ hierarchySources B.hierarchy, (ownedLevels J).Nonempty

namespace HardBandGeometryOnV2

variable {D : Trial} {K : Constants D.β} {μ : Profile D.s} {i : ℕ}
  {B : HardBandDataV2 D μ}

theorem cutsOn (h : HardBandGeometryOnV2 D K μ i B) :
    Geometry.CutInputV2 D K i false B.cuts :=
  h.cuts_eq.symm ▸ Geometry.buildTrialBandCuts_v2 D K i false h.analytic

theorem unshortened (h : HardBandGeometryOnV2 D K μ i B) :
    B.hierarchy.guardBottom = false := by
  letI : NullSingletonClass (freeMeasure D) := ⟨h.atomless⟩
  rw [h.hierarchyOn.1]
  rfl

theorem overlayOn (h : HardBandGeometryOnV2 D K μ i B) (O : Overlay)
    (saved : B.overlay = some O) :
    OverlayOnV2 D B.cuts (hierarchySources B.hierarchy) 0 0 O := by
  by_cases hbase : retainedIncreasing D μ B.cuts = 0
  · by_cases helig : bandScale D.N D.ρ ≤ bandValue D.s i
    · exact h.priorCompatible helig hbase O ((h.zero_preserves_prior helig hbase).symm.trans saved)
    · rw [(h.ineligible (lt_of_not_ge helig)).2] at saved
      simp at saved
  · obtain ⟨domain, hO, hs⟩ := h.positive_completes hbase
    rw [← Option.some.inj (hO.symm.trans saved)]
    exact Geometry.buildExtractionOverlay_on_canonical h.cutsOn 0 0 _
      domain hs h.cdfContinuous.continuousOn

theorem inputZero_of_baseZero (hbase : retainedIncreasing D μ B.cuts = 0) :
    B.input.measure = 0 := by
  change (retainedIncreasing D μ B.cuts).restrict
    (listedParts (B.hierarchy.bottom.map (finalCore B.hierarchy))) = 0
  rw [hbase, Measure.restrict_zero]

theorem noOverlayInputZero (h : HardBandGeometryOnV2 D K μ i B) (saved : B.overlay = none) :
    B.input.measure = 0 := by
  apply inputZero_of_baseZero
  by_contra hpos
  obtain ⟨_, hO, _⟩ := h.positive_completes hpos
  rw [saved] at hO
  simp at hO

theorem extractionOn (h : HardBandGeometryOnV2 D K μ i B)
    (ranks : SKPortable.AtomlessQuantileOrderStatement)
    (gap : ∀ q ∈ B.cuts.retained, D.ρ / 2 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1) :
    ExtractionDomainV2 D B.input i (hierarchySources B.hierarchy) 0 0 := by
  letI : NullSingletonClass (freeMeasure D) := ⟨h.atomless⟩
  exact Geometry.hardExtractionInputOnHullV2_domain ranks D μ K i B.hierarchy
    B.overlay h.cutsOn h.traversal gap h.noOverlayInputZero h.overlayOn

theorem conservesBand (h : HardBandGeometryOnV2 D K μ i B) :
    (freeMeasure D).restrict (cdfBand D i) =
      cutOmitted D B.cuts + retainedConstant D μ B.cuts + B.hierarchy.charged + B.input.measure := by
  letI : NullSingletonClass (freeMeasure D) := ⟨h.atomless⟩
  have hc := Geometry.buildHardHierarchyV2_conserves_band h.cutter h.windows D μ K i
    h.analytic h.timePositive B.overlay
  change cutOmitted D _ + retainedConstant D μ _ + _ + _ = _ at hc
  rw [← h.cuts_eq, ← h.hierarchyOn.1] at hc
  exact hc.symm

end HardBandGeometryOnV2

structure HardBandPaymentsOnV2 (D : Trial) (K : Constants D.β) (μ : Profile D.s)
    (i : ℕ) (B : HardBandDataV2 D μ) (C : ℝ) : Prop where
  geometry : HardBandGeometryOnV2 D K μ i B
  hierarchy : HardHierarchyBounds D i B.hierarchy B.input B.firstPayment B.hierarchyPayment C C
  firstVariance : integratedVariance D (retainedConstant D μ B.cuts) ≤ B.firstPayment
  hierarchyVariance : integratedVariance D B.hierarchy.charged ≤ B.hierarchyPayment
  maskVariance : integratedVariance D (cutOmitted D B.cuts) ≤ B.maskPayment
  maskBound : B.maskPayment ≤ C * logSize D.N^C * (varianceBudget D.N D.β D.ρ +
    (clockMass D.N D.β D.ρ * D.s)⁻¹ + (clockMass D.N D.β D.ρ * endpointWidth D.N)⁻¹)
  retained :
    ∀ q : Level, q ∈ B.cuts.retained →
      let v := bandValue D.s i
      bandScale D.N D.ρ ≤ v ∧ v / C ≤ (q : ℝ) ∧ (q : ℝ) ≤ C * v ∧
      expectedSelfOverlap D q ≤ C * v ∧ (varianceMap D q : ℝ) ≤ C * v ∧
      |rightCurvature D (varianceMap D q)| ≤ C * bottomWidth D.N D.ρ ∧
      |rightCurvature D (varianceMap D q)| ≤ C * v ∧
      D.ρ / 2 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1
  inputMass : B.input.measure.real univ ≤ 2 * bandValue D.s i

structure HardComparisonWidthV2 where
  prefactor : ℝ
  exponent : ℝ
  bound : ℝ
  prefactor_ge_one : 1 ≤ prefactor
  prefactor_le : prefactor ≤ bound
  exponent_nonneg : 0 ≤ exponent
  exponent_le : exponent ≤ bound

def HardComparisonWidthV2.width (W : HardComparisonWidthV2) (D : Trial) : ℝ :=
  comparisonWidth D .hard W.prefactor W.exponent

def HardComparisonWidthOnV2 (D : Trial) {μ : Profile D.s} (I : Finset ℕ)
    (B : ℕ → HardBandDataV2 D μ) (W : HardComparisonWidthV2) : Prop :=
  0 ≤ W.width D ∧ (W.width D)^2 ≤ W.bound * logSize D.N ^ W.bound * D.s ∧
  ∀ i ∈ I, (B i).input.measure ≠ 0 → W.width D ≤ bandValue D.s i

structure HardPhysicalVarianceOnV2 (D : Trial) (K : Constants D.β) (μ : Profile D.s)
    (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ) (C : ℝ) : Prop where
  size : 2 ≤ D.N
  timePositive : 0 < D.ρ
  timeLtOne : D.ρ < 1
  trial : HardTrialAgainst D μ
  standing : SectionFive D K .hard
  scales : HardGeometryScaleDomain K D.N D.ρ
  bands : ∀ i, i ∈ I ↔ bandValue D.s i ≤ 1
  bandCount : (I.card : ℝ) ≤ C * logSize D.N
  bandDecomposition : freeMeasure D = ∑ i ∈ I, (freeMeasure D).restrict (cdfBand D i)
  payments : ∀ i ∈ I, HardBandPaymentsOnV2 D K μ i (B i) C
  varianceIntegrable : Integrable (varianceIntegrand D) (freeMeasure D)
  thermalIntegrable : Integrable (thermalSquare D) (freeMeasure D)
  mismatchIntegrable : Integrable (hardMismatch D) (freeMeasure D)
  defect_eq : defect D = integratedVariance D (freeMeasure D) +
    (∫ q, thermalSquare D q ∂freeMeasure D) + (∫ q, hardMismatch D q ∂freeMeasure D)
  thermal : D.ρ * (∫ q, thermalSquare D q ∂freeMeasure D) ≤
    C * logSize D.N^C * (D.ρ / (clockMass D.N D.β D.ρ * D.s))
  mismatch : D.ρ * (∫ q, hardMismatch D q ∂freeMeasure D) ≤ D.ρ * (hardRadius D.N D.ρ)^2
  paid : ∑ i ∈ I, D.ρ * ((B i).maskPayment + (B i).firstPayment + (B i).hierarchyPayment) ≤
    C * logSize D.N^C * (D.ρ * varianceBudget D.N D.β D.ρ +
      D.ρ / (clockMass D.N D.β D.ρ * endpointWidth D.N) + D.ρ / (clockMass D.N D.β D.ρ * D.s))
  cdfContinuous : Continuous (fun q : Level => cdf D q)
  atomless : ∀ q : Level, (freeMeasure D) {q} = 0
  cdfImage : ∀ q : Level, Paper.parisiCDF (imageProfile D) (varianceMap D q) = cdf D q
  meanSlope : ∀ p q : Level, p ∈ freeSupport D → q ∈ freeSupport D →
    |expectedSelfOverlap D p - expectedSelfOverlap D q| ≤ 4 * |(p : ℝ) - (q : ℝ)|

def HardRadiusChoiceV2 (D : Trial) {μ : Profile D.s} (I : Finset ℕ)
    (B : ℕ → HardBandDataV2 D μ) (precision : ℝ) :=
  {i : ℕ // i ∈ I ∧ orderedTest ((B i).test precision) ≠ 0} →
    {a : ℝ // endpointWidth D.N ≤ a}

def hardRadiusSumV2 (D : Trial) {μ : Profile D.s} (I : Finset ℕ)
    (B : ℕ → HardBandDataV2 D μ) (precision : ℝ) (a : HardRadiusChoiceV2 D I B precision) : ℝ :=
  ∑ i ∈ I, if h : i ∈ I ∧ orderedTest ((B i).test precision) ≠ 0 then
    hardRadiusPrice D i ((B i).test precision) (a ⟨i,h⟩).val
  else 0

end SKUpper
