module
public import SKUpper.Definitions.Partitions
public import SKUpper.Definitions.Observables
public import SKUpper.Statements.Closure

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

structure HardBandData where
  cuts : CutData
  sources : BandCutSources
  hierarchy : Hierarchy
  input : ExtractionInput
  maskPayment : ℝ
  firstPayment : ℝ
  hierarchyPayment : ℝ

def HardNode (N : ℕ) (β cutoff : ℝ) (j : ℕ) (D : Trial) : Prop :=
  D.N = N ∧ D.β = β ∧
    D.ρ = (doublingStep (hardStart N) (middleStart N cutoff) j).1 ∧ HardTrial D

def hardMismatch (D : Trial) : Level → ℝ :=
  fun q => (expectedSelfOverlap D q - (q : ℝ))^2

def HardBandPaymentsOn (D : Trial) (K : Constants D.β) (μ : Profile D.s)
    (i : ℕ) (B : HardBandData) (C : ℝ) : Prop :=
  let ν := freeMeasure D
  let H := bottomWidth D.N D.ρ
  let u := bandScale D.N D.ρ
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let Q := varianceBudget D.N D.β D.ρ
  let η := B.input.measure
  let L := logSize D.N
  BandCutsOn D K i false B.cuts B.sources ∧
  HardHierarchyCertificate D μ K i false B.hierarchy B.cuts B.input
    B.firstPayment B.hierarchyPayment ∧
  HardHierarchyBounds D i B.hierarchy B.input B.firstPayment B.hierarchyPayment C C ∧
  ν.restrict (cdfBand D i) =
    cutOmitted D B.cuts + retainedConstant D μ B.cuts + B.hierarchy.charged + η ∧
  integratedVariance D (cutOmitted D B.cuts) ≤ B.maskPayment ∧
  B.maskPayment ≤ C * L^C * (Q + (M * D.s)⁻¹ + (M * endpointWidth D.N)⁻¹) ∧
  (∀ q : Level, q ∈ B.cuts.retained →
    u ≤ v ∧ v / C ≤ (q : ℝ) ∧ (q : ℝ) ≤ C * v ∧
    expectedSelfOverlap D q ≤ C * v ∧ (varianceMap D q : ℝ) ≤ C * v ∧
    |rightCurvature D (varianceMap D q)| ≤ C * H ∧
    |rightCurvature D (varianceMap D q)| ≤ C * v ∧
    D.ρ / 2 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1) ∧
  η.real univ ≤ 2 * v

def HardPhysicalVarianceOn (D : Trial) (K : Constants D.β) (μ : Profile D.s)
    (I : Finset ℕ) (B : ℕ → HardBandData) (C : ℝ) : Prop :=
  let ν := freeMeasure D
  let T := endpointWidth D.N
  let M := clockMass D.N D.β D.ρ
  let Q := varianceBudget D.N D.β D.ρ
  let L := logSize D.N
  let Δ := comparisonWidth D .hard C C
  2 ≤ D.N ∧ 0 < D.ρ ∧ D.ρ < 1 ∧
  HardTrialAgainst D μ ∧ SectionFive D K .hard ∧
  HardGeometryScaleDomain K D.N D.ρ ∧
  (∀ i, i ∈ I ↔ bandValue D.s i ≤ 1) ∧
  (I.card : ℝ) ≤ C * L ∧
  ν = ∑ i ∈ I, ν.restrict (cdfBand D i) ∧
  (∀ i ∈ I, HardBandPaymentsOn D K μ i (B i) C) ∧
  Integrable (varianceIntegrand D) ν ∧
  Integrable (thermalSquare D) ν ∧
  Integrable (hardMismatch D) ν ∧
  defect D = integratedVariance D ν + (∫ q, thermalSquare D q ∂ν) +
    (∫ q, hardMismatch D q ∂ν) ∧
  D.ρ * (∫ q, thermalSquare D q ∂ν) ≤ C * L^C * (D.ρ / (M * D.s)) ∧
  D.ρ * (∫ q, hardMismatch D q ∂ν) ≤ D.ρ * (hardRadius D.N D.ρ)^2 ∧
  ∑ i ∈ I, D.ρ * ((B i).maskPayment + (B i).firstPayment + (B i).hierarchyPayment)
    ≤ C * L^C * (D.ρ * Q + D.ρ / (M * T) + D.ρ / (M * D.s)) ∧
  Δ^2 ≤ C * L^C * D.s ∧
  (∀ i ∈ I, (B i).input.measure ≠ 0 → Δ ≤ bandValue D.s i) ∧
  Continuous (fun q : Level => cdf D q) ∧
  (∀ q : Level, (freeMeasure D) {q} = 0) ∧
  (∀ q : Level, Paper.parisiCDF (imageProfile D) (varianceMap D q) = cdf D q) ∧
  (∀ p q : Level, p ∈ freeSupport D → q ∈ freeSupport D →
    |expectedSelfOverlap D p - expectedSelfOverlap D q| ≤ 4 * |(p : ℝ) - (q : ℝ)|)

def HardIntegratedFourthOn (D : Trial) (C : ℝ) : Prop :=
  let ν := freeMeasure D
  let M := clockMass D.N D.β D.ρ
  let fullPrice := C * logSize D.N^C / M
  let prefixFourth := fun q => ∫ y, |centeredSelf D q y|^4 ∂physicalLaw D
  let pairFourth := fun q => ∫ y, |centeredOverlap D q y|^4 ∂replicaLaw D q
  let thermalFourth := fun q => ∫ y, |thermalResidual D q y|^4 ∂replicaLaw D q
  Integrable prefixFourth ν ∧ Integrable pairFourth ν ∧ Integrable thermalFourth ν ∧
  (∫ q, prefixFourth q ∂ν) ≤ fullPrice ∧ (∫ q, pairFourth q ∂ν) ≤ fullPrice ∧
  (∫ q, thermalFourth q ∂ν) ≤ fullPrice

def hardLaterTailSq (D : Trial) (p : Level) (a : ℝ) : ℝ :=
  ∫ z, (max 0 (|centeredSelf D p z| - a))^2 ∂physicalLaw D

def HardRadiusChoice (D : Trial) (I : Finset ℕ) (B : ℕ → HardBandData) (precision : ℝ) :=
  {i : ℕ // i ∈ I ∧ orderedTest (extractIndexed D (B i).input precision) ≠ 0} →
    {a : ℝ // endpointWidth D.N ≤ a}

def hardRadiusPrice (D : Trial) (i : ℕ) (X : IndexedTest) (a : ℝ) : ℝ :=
  let M := clockMass D.N D.β D.ρ
  a / M + endpointWidth D.N * Real.sqrt
    (bandValue D.s i * orderedOverflow D (orderedTest X) a / M)

def hardRadiusSum (D : Trial) (I : Finset ℕ) (B : ℕ → HardBandData) (precision : ℝ)
    (a : HardRadiusChoice D I B precision) : ℝ :=
  ∑ i ∈ I, if h : i ∈ I ∧ orderedTest (extractIndexed D (B i).input precision) ≠ 0 then
    hardRadiusPrice D i (extractIndexed D (B i).input precision) (a ⟨i,h⟩).val
  else 0

def hardBeforeCapPrice (D : Trial) : ℝ :=
  let M := clockMass D.N D.β D.ρ
  D.ρ * varianceBudget D.N D.β D.ρ + D.ρ / (M * endpointWidth D.N) +
    D.ρ / (M * D.s) + signedBudget D.N D.β D.ρ + D.ρ * (hardRadius D.N D.ρ)^2

end SKUpper
