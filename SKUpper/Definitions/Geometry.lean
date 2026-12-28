module
public import SKUpper.Definitions.Physical

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal Classical
namespace SKUpper

def bandValue (s : ℝ) (j : ℕ) := (2:ℝ)^j*s

def cdfBand (D : Trial) (j : ℕ) : Set Level :=
  let v := bandValue D.s j
  {q | v ≤ 1 ∧ v ≤ cdf D q ∧ (cdf D q < 2*v ∨ (1 < 2*v ∧ cdf D q = 1))}

def hardNear (D : Trial) (j : ℕ) (far : ℝ) := cdfBand D j ∩
  {q | (varianceMap D q:ℝ) ≤ far*bandValue D.s j}

def middleNear (D : Trial) (j : ℕ) (far : ℝ) := hardNear D j far ∩
  {q | (q:ℝ) ≤ min 1 (2*far*bandValue D.s j)}

def farShell (D : Trial) (j m : ℕ) (far : ℝ) : Set Level :=
  let b := ((2:ℝ)^m)⁻¹
  cdfBand D j ∩ {q | 1 ≤ m ∧ 0 < (q:ℝ) ∧ (q:ℝ) < 1 ∧ far*bandValue D.s j < (varianceMap D q:ℝ)
    ∧ b ≤ (varianceMap D q:ℝ) ∧ (varianceMap D q:ℝ) < 2*b}

def farMeshShell (D : Trial) (j m : ℕ) (far : ℝ) : Set Level :=
  farShell D j m far ∪ {q | m = 1 ∧ (q:ℝ) = 1 ∧ q ∈ cdfBand D j ∧
    far*bandValue D.s j < (varianceMap D q:ℝ)}

def physicalInterior : Set Level := {q | 0 < (q:ℝ) ∧ (q:ℝ) < 1}

def restrictedQuantile (η : Measure Level) (w : ℝ) : Level :=
  projIcc 0 1 (by norm_num) (sInf {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ η.real {q | (q:ℝ) ≤ x}})

def rankSlice (η : Measure Level) (a b : ℝ) : Measure Level :=
  (volume.restrict (Ioo a b)).map (restrictedQuantile η)

def windowLaw (η : Measure Level) (a b : ℝ) :=
  (ENNReal.ofReal (b-a))⁻¹ • rankSlice η a b

def occupiedHull (η : Measure Level) (f : Level → ℝ) : Set ℝ :=
  if η = 0 then ∅ else Icc (essInf f η) (essSup f η)

structure CutData where
  domain : Set Level
  retained : Set Level
  retainedBorel : MeasurableSet retained
  ambient : Measure Level
  physicalHull : Set ℝ
  meanHull : Set ℝ
  nearPositions : Finset Level
  farPositions : Finset Level
  positions : Finset Level
  counted : Finset Level
  countedSubset : counted ⊆ positions
  removed : List (Set Level)
  removedBorel : ∀ r ∈ removed, MeasurableSet r
  nearGenerators : List (Set Level)
  farGenerators : List (Set Level)
  countedFarGenerators : List (Set Level)
  parts : List (Set Level)
  partsBorel : ∀ p ∈ parts, MeasurableSet p
  rightAt : Level → Bool
  owner : Level → Option ℕ

def retainedIncreasing (D : Trial) (μ : Profile D.s) (cuts : CutData) : Measure Level :=
  let O := atProfile D μ
  ((freeRanks D.s).restrict {w | increasingBlock O ⌊w/endpointWidth O.N⌋₊ ∧
    freeQuantile D w ∈ cuts.retained}).map (freeQuantile D)

def retainedConstant (D : Trial) (μ : Profile D.s) (cuts : CutData) : Measure Level :=
  let O := atProfile D μ
  ((freeRanks D.s).restrict {w | ¬ increasingBlock O ⌊w/endpointWidth O.N⌋₊ ∧
    freeQuantile D w ∈ cuts.retained}).map (freeQuantile D)

def firstParentRanks (D : Trial) (μ : Profile D.s) (cuts : CutData) (i : ℕ) : Measure ℝ :=
  (freeRanks D.s).restrict {w | ⌊w / endpointWidth D.N⌋₊ = i ∧
    ¬ increasingBlock (atProfile D μ) i ∧ freeQuantile D w ∈ cuts.retained}

def increasingCarrier (D : Trial) (μ : Profile D.s) (cuts : CutData) : Set Level :=
  {q | let w := cdf D q - D.s
       q ∈ cuts.retained ∧ w ∈ Ioo 0 (1-D.s) ∧
         increasingBlock (atProfile D μ) ⌊w/endpointWidth D.N⌋₊ ∧ freeQuantile D w = q}

structure OwnedInterval where
  lo : Level
  hi : Level
  ordered : lo ≤ hi
  ownsLo : Bool
  ownsHi : Bool

def ownedLevels (I : OwnedInterval) : Set Level :=
  {q | (I.lo < q ∨ (I.ownsLo = true ∧ I.lo=q)) ∧ (q < I.hi ∨ (I.ownsHi = true ∧ q=I.hi))}

def ownedLength (I : OwnedInterval) : ℝ := (I.hi : ℝ) - (I.lo : ℝ)

def listedParts (parts : List (Set Level)) : Set Level := ⋃ p ∈ parts, p

def lowerEnd (s : Set Level) (q : Level) : Prop := s ≠ ∅ ∧ q ∈ closure s ∧ ∀ x ∈ s, q ≤ x

def upperEnd (s : Set Level) (q : Level) : Prop := s ≠ ∅ ∧ q ∈ closure s ∧ ∀ x ∈ s, x ≤ q

structure BoundaryFlags where
  member : Set ℕ
  lower : Set ℕ
  upper : Set ℕ
  declared : Prop
  counted : Prop

def boundaryFlags (gs : List (Set Level)) (q : Level) (declared counted : Prop) : BoundaryFlags :=
  ⟨{i | ∃ p, gs[i]? = some p ∧ q ∈ p}, {i | ∃ p, gs[i]? = some p ∧ lowerEnd p q},
    {i | ∃ p, gs[i]? = some p ∧ upperEnd p q}, declared, counted⟩

def CutData.generating (C : CutData) := C.nearGenerators ++ C.farGenerators

def CutData.flags (C : CutData) (q : Level) : BoundaryFlags :=
  boundaryFlags C.generating q (q ∈ C.positions) (q ∈ C.counted)

structure Core where
  width : ℝ
  cell : OwnedInterval
  untrimmed : OwnedInterval
  guarded : Option OwnedInterval
  flanks : Option (ProbabilityMeasure Level × ProbabilityMeasure Level)
  address : List ℕ
  reserveEnds : List OwnedInterval
  guardEnds : List OwnedInterval

structure HardMesh where
  parent : List Core
  cells : List OwnedInterval
  children : Fin cells.length → Option Core

structure Hierarchy where
  cuts : CutData
  firstParents : List ℕ
  guardBottom : Bool
  root : Option Core
  formed : List (List Core)
  chain : List (List Core)
  bottom : List Core
  meshes : List HardMesh
  paidPieces : List OwnedInterval
  charged : Measure Level
  positions : Finset Level

structure Overlay where
  cuts : CutData
  positions : Finset Level
  counted : Finset Level
  countedSubset : counted ⊆ positions
  physicalOrigin : ℝ
  cdfOrigin : ℝ
  physicalMesh : List OwnedInterval
  cdfMesh : List OwnedInterval
  coreSources : List OwnedInterval
  parts : List (Set Level)
  partsBorel : ∀ p ∈ parts, MeasurableSet p
  rightAt : Level → Bool
  owner : Level → Option ℕ

def Overlay.generators (o : Overlay) :=
  o.cuts.nearGenerators ++ o.cuts.countedFarGenerators ++
  (o.physicalMesh ++ o.cdfMesh ++ o.coreSources).map ownedLevels

def Overlay.flags (o : Overlay) (q : Level) : BoundaryFlags × BoundaryFlags :=
  (o.cuts.flags q, boundaryFlags o.generators q (q ∈ o.positions) (q ∈ o.counted))

def overlayCount (o : Overlay) := 1+o.counted.card+o.parts.length

def sliceMass (b : ℝ) (j : ℕ) := b/(2:ℝ)^j

def dyadicSlice (η : Measure Level) (j : ℕ) :=
  let b := η.real univ
  rankSlice η (b-2*sliceMass b j) (b-sliceMass b j)

def rectangleLaw (η : Measure Level) (j : ℕ) :=
  (ENNReal.ofReal (sliceMass (η.real univ) (j+1)))⁻¹ •
    (dyadicSlice η (j+1)).prod (dyadicSlice η j)

structure Rectangle where
  core : ℕ
  part : ℕ
  gapBin : ℕ
  rankIndex : ℕ
  positiveIndex : 1 ≤ rankIndex
  piece : Measure Level
  piecePositive : 0 < piece.real univ

structure IndexedTest where
  input : Measure Level
  depth : ℕ
  overlay : Option Overlay
  pieces : List Rectangle

def orderedTest (X : IndexedTest) := (X.pieces.map (fun R => rectangleLaw R.piece R.rankIndex)).sum

def representativeLaw (R : Rectangle) :=
  (ENNReal.ofReal (sliceMass (R.piece.real univ) R.rankIndex))⁻¹ • rectangleLaw R.piece R.rankIndex

def diagonalMap (z : Level × Level) : Level × Level := (z.2,z.2)

def diagonalTest (X : IndexedTest) := (orderedTest X).map diagonalMap

def RestrictedRankStatement : Prop :=
  ∀ η : Measure Level, η univ < ⊤ → 0 < η.real univ →
    Measurable (restrictedQuantile η) ∧ rankSlice η 0 (η.real univ) = η ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ η.real univ → IsProbabilityMeasure (windowLaw η a b)

def RectangleMarginalsStatement : Prop :=
  ∀ (η : Measure Level) (j : ℕ), η univ < ⊤ → 0 < η.real univ → 1 ≤ j →
    (rectangleLaw η j).map Prod.snd = dyadicSlice η j ∧
    (rectangleLaw η j).map Prod.fst = (2:ℝ≥0∞) • dyadicSlice η (j+1) ∧
    ((∀ p : Level, η {p} = 0) → ∀ᵐ z ∂rectangleLaw η j, z.2 < z.1)

end SKUpper
