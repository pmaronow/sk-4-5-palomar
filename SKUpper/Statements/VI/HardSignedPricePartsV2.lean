module
public import SKUpper.Definitions.Local.VI.HardV2
public import SKUpper.Statements.III.RecoveryBoundV3
public import SKUpper.Statements.III.NonreservedPriceV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

def HardSignedPricePhysicalVarianceOnceV2Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ cutoff : ℝ, 0 < cutoff →
    ∃ K : Constants β, K.cutoff = cutoff ∧ ∃ Cgeom : ℝ, 1 ≤ Cgeom ∧
      ∃ W : HardComparisonWidthV2,
        ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ j ∈ doublingNodes (hardStart N) (middleStart N cutoff),
          ∀ (D : Trial) (hβ : D.β = β), HardNode N β cutoff j D →
            ∃ (μ : Profile D.s) (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ),
              HardPhysicalVarianceOnV2 D (hβ.symm ▸ K) μ I B Cgeom ∧
              HardComparisonWidthOnV2 D I B W

def HardClipAnchorOnV2 (D : Trial) : Prop :=
  Measurable (clipMean D) ∧
  ∀ q : Level,
    let f := fun z : Sample D =>
      ∑ σ : QuantitativePaper.Configuration D.N, ∑ τ : QuantitativePaper.Configuration D.N,
        (terminalKernel D q z).real {σ} * (terminalKernel D q z).real {τ} *
          clip (endpointWidth D.N) (QuantitativePaper.overlap D.N σ τ - expectedSelfOverlap D q)
    Integrable f (physicalLaw D) ∧ clipMean D q = ∫ z, f z ∂physicalLaw D

def HardIndexedOnV2 (D : Trial) {μ : Profile D.s} (i : ℕ) (B : HardBandDataV2 D μ)
    (precision : ℝ) : Prop :=
  let E := B.input
  let X := B.test precision
  let π := orderedTest X
  let T := endpointWidth D.N
  let πw := π.withDensity (fun z => ENNReal.ofReal (responseWeight D z))
  X.input = E.measure ∧ X.overlay = B.overlay ∧ X.depth = exteriorDepth D.N precision ∧
  1 ≤ X.depth ∧ (π = 0 ↔ E.measure = 0) ∧
  (π ≠ 0 → bandScale D.N D.ρ ≤ bandValue D.s i) ∧
  IsFiniteMeasure π ∧
  π.map Prod.snd ≤ E.measure ∧ π.map Prod.fst ≤ (2 : ℝ≥0∞) • E.measure ∧
  (π.map Prod.fst).restrict E.carrier = π.map Prod.fst ∧
  (π.map Prod.snd).restrict E.carrier = π.map Prod.snd ∧
  (π.map Prod.fst).restrict B.rawInput.carrier = π.map Prod.fst ∧
  E.measure.real univ - π.real univ = ((2 : ℝ)^X.depth)⁻¹ * E.measure.real univ ∧
  (∀ᵐ z ∂π, z.1 ∈ E.carrier ∧ z.2 ∈ E.carrier ∧ z.2 < z.1 ∧
    (z.1 : ℝ) - (z.2 : ℝ) ≤ T ∧ (freeMeasure D).real (Icc z.2 z.1) ≤ T ∧
    multiplierGap D z.1 / multiplierGap D z.2 ∈ Icc (1/2 : ℝ) 2 ∧
    0 < multiplierGap D z.2 ∧ D.ρ / multiplierGap D z.2 ≤ 2) ∧
  (∀ w : Level, π.real {z | z.2 ≤ w ∧ w ≤ z.1} ≤ T) ∧
  (∀ R ∈ X.pieces,
    (rectangleLaw R.piece R.rankIndex).real univ = sliceMass (R.piece.real univ) R.rankIndex ∧
    sliceMass (R.piece.real univ) R.rankIndex ≤ 2 * T) ∧
  (∀ O, B.overlay = some O → O.parts.length ≤ 2 * O.counted.card + 1) ∧
  (∀ O, B.overlay = some O →
    ∀ c p g : ℕ, c < E.cores.length → p < O.parts.length → g < E.gapDepth →
    let η := extractionPieceV2 D E O c p g
    let b := η.real univ
    let missing := rankSlice η (b - b/(2:ℝ)^X.depth) b
    let rows := X.pieces.filter (fun r => decide (r.core = c ∧ r.part = p ∧ r.gapBin = g))
    (rows.map (fun r => (rectangleLaw r.piece r.rankIndex).map Prod.snd)).sum + missing = η ∧
    missing.real univ = b/(2:ℝ)^X.depth) ∧
  OrderedParityLists X ∧
  diagonalTest X = π.map diagonalMap ∧
  (diagonalTest X).map Prod.fst = π.map Prod.snd ∧ (diagonalTest X).map Prod.snd = π.map Prod.snd ∧
  Measurable (responseWeight D) ∧
  πw ≤ (2 : ℝ≥0∞) • π ∧
  πw.map Prod.snd ≤ (2 : ℝ≥0∞) • E.measure ∧
  πw.map Prod.fst ≤ (4 : ℝ≥0∞) • E.measure ∧
  (πw.map diagonalMap).map Prod.fst = πw.map Prod.snd ∧
  (πw.map diagonalMap).map Prod.snd = πw.map Prod.snd

def HardRecoveryOnV2 (D : Trial) {μ : Profile D.s} (i : ℕ) (B : HardBandDataV2 D μ)
    (Cgeom precision C output : ℝ) : Prop :=
  let X := B.test precision
  let M := clockMass D.N D.β D.ρ
  let T := endpointWidth D.N
  let v := bandValue D.s i
  let π := orderedTest X
  (π = 0 → recoveryTerm D X = 0 ∧ ∀ a, orderedOverflow D π a = 0) ∧
  (π ≠ 0 → ∃ O : Overlay,
    X.overlay = some O ∧ recoveryCellCount X = overlayCount O ∧
    (∃ bins : List (Set ℝ), RecoveryBinsOn D B.input bins ∧
      (bins.length : ℝ) ≤ (8 * Cgeom + 3) * (1 + v / T)) ∧
    D.ρ * integratedVariance D B.input.measure ≤ recoveryTerm D X +
      C * logSize D.N^C * D.ρ * ((1 + (overlayCount O : ℝ)) / (M * v) + (M * T)⁻¹) +
      C * (D.N : ℝ)^(-output))

def HardNonreservedOnV2 (D : Trial) (K : Constants D.β) {μ : Profile D.s} (i : ℕ)
    (B : HardBandDataV2 D μ) (W : HardComparisonWidthV2)
    (Cgeom precision A k Csite output : ℝ) : Prop :=
  orderedTest (B.test precision) ≠ 0 →
    NonreservedPricingDomainV2 D K .hard i B.input precision (W.width D) W.bound Cgeom ∧
    NonreservedBandPriceV2 D K .hard i B.input precision output A k Csite

def HardCapToMarginalOnV2 (D : Trial) (i : ℕ) (X : IndexedTest) : Prop :=
  let π := orderedTest X
  ∀ (a C₀ k₀ : ℝ) (F : Set Level), endpointWidth D.N ≤ a → 0 ≤ C₀ → 0 < k₀ →
    MeasurableSet F → (π.map Prod.fst).restrict F = π.map Prod.fst →
    (∀ p ∈ F, Real.sqrt (hardLaterTailSq D p a) ≤ C₀ * (D.N : ℝ)^(-k₀)) →
    orderedOverflow D π a ≤ 4 * C₀^2 * bandValue D.s i * (D.N : ℝ)^(-2*k₀)

def HardSignedPriceCapToMarginalReceiptV2Statement : Prop :=
  ∀ (D : Trial) (μ : Profile D.s) (i : ℕ) (B : HardBandDataV2 D μ) (precision : ℝ),
    2 ≤ D.N → 0 < D.ρ → HardIndexedOnV2 D i B precision →
    B.input.measure.real univ ≤ 2 * bandValue D.s i →
      HardCapToMarginalOnV2 D i (B.test precision)

end SKUpper
