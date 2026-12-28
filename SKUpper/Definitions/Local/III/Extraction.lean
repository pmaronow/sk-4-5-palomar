module
public import SKUpper.Definitions.Selection

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def RectangleExtractionOn (D : Trial) (E : ExtractionInput) (i : ℕ) (precision : ℝ) : Prop :=
  2 ≤ D.N ∧ 0 < D.ρ ∧ 0 < precision ∧ Measurable (multiplierGap D) ∧
  (∀ x y : Level, x ≤ y → (freeMeasure D).real (Icc x y) ≤ cdf D y - cdf D x) ∧
  ExtractionDomain D E i

def ExtractionMeshOn (D : Trial) (E : ExtractionInput) (i : ℕ) (A : ℝ) : Prop :=
  0 < A ∧ 0 < bandValue D.s i ∧ Continuous (cdf D) ∧
  (∀ x ∈ E.cuts.physicalHull, ∀ y ∈ E.cuts.physicalHull, |x-y| ≤ A * bandValue D.s i) ∧
  (∀ x ∈ E.cuts.meanHull, ∀ y ∈ E.cuts.meanHull, |x-y| ≤ A * bandValue D.s i)

def ExtractionMeshReport (D : Trial) (E : ExtractionInput) (i : ℕ) (A : ℝ) : Prop :=
  let v := bandValue D.s i
  let T := endpointWidth D.N
  (∀ q : Level, (q : ℝ) ∈ E.cuts.physicalHull → cdf D q ∈ Icc v (2*v)) ∧
  ∀ O, E.overlay = some O →
    (∀ f, (f = O.physicalMesh ∨ f = O.cdfMesh) →
      ∃ positions : Finset Level, (∀ q, q ∈ positions ↔ OwnedEnds f q) ∧
        (positions.card : ℝ) ≤ (A + 3) * (1 + v/T)) ∧
    O.parts.length ≤ 2 * O.counted.card + 1

def ExtractionRankReport (D : Trial) (E : ExtractionInput) (X : IndexedTest) : Prop :=
  X.input = E.measure ∧ X.overlay = E.overlay ∧
  (orderedTest X).map Prod.snd ≤ E.measure ∧
  (orderedTest X).map Prod.fst ≤ (2 : ℝ≥0∞) • E.measure ∧
  E.measure.real univ - (orderedTest X).real univ = ((2 : ℝ)^X.depth)⁻¹ * E.measure.real univ ∧
  (orderedTest X = 0 ↔ E.measure = 0) ∧
  ∀ O, E.overlay = some O → ∀ c p g : ℕ, c < E.cores.length → p < O.parts.length →
    g < E.gapDepth →
    let η := extractionPiece D E O c p g
    let b := η.real univ
    let residual := rankSlice η (b - b/(2 : ℝ)^X.depth) b
    let rows := X.pieces.filter (fun r => decide (r.core = c ∧ r.part = p ∧ r.gapBin = g))
    (rows.map (fun r => (rectangleLaw r.piece r.rankIndex).map Prod.snd)).sum + residual = η ∧
    residual.real univ = b/(2 : ℝ)^X.depth

def ExtractionRectangleWeights (D : Trial) (X : IndexedTest) : Prop :=
  ∀ R ∈ X.pieces,
    let b := sliceMass (R.piece.real univ) R.rankIndex
    (rectangleLaw R.piece R.rankIndex).real univ = b ∧ b ≤ 2 * endpointWidth D.N ∧
    IsProbabilityMeasure (representativeLaw R) ∧
    ENNReal.ofReal b • representativeLaw R = rectangleLaw R.piece R.rankIndex

def ExtractionPairGeometry (D : Trial) (X : IndexedTest) : Prop :=
  ∀ᵐ z ∂orderedTest X, z.2 < z.1 ∧ (z.1 : ℝ) - (z.2 : ℝ) ≤ endpointWidth D.N ∧
    (freeMeasure D).real (Icc z.2 z.1) ≤ endpointWidth D.N ∧
    multiplierGap D z.1 / multiplierGap D z.2 ∈ Icc (1/2 : ℝ) 2

def ExtractionFixedStrips (D : Trial) (X : IndexedTest) : Prop :=
  ∀ w : Level, (orderedTest X).real {z | z.2 ≤ w ∧ w ≤ z.1} ≤ endpointWidth D.N

def ExtractionEarlierDiagonal (X : IndexedTest) : Prop :=
  diagonalTest X = ((orderedTest X).map Prod.snd).map (fun q => (q, q)) ∧
  (diagonalTest X).map Prod.snd = (orderedTest X).map Prod.snd

end SKUpper
