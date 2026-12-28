module
public import SKUpper.Definitions.Response
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal Classical
namespace SKUpper

def IsIntervalPart (p : Set Level) : Prop :=
  ∀ x ∈ p, ∀ y ∈ p, Icc x y ⊆ p

def OrderedParts (parts : List (Set Level)) : Prop :=
  (∀ p ∈ parts, p ≠ ∅ ∧ IsIntervalPart p) ∧
  (∀ i j : Fin parts.length, i ≠ j → Disjoint (parts[i.val]'i.isLt) (parts[j.val]'j.isLt)) ∧
  ∀ i j : Fin parts.length, i < j →
    ∀ x ∈ parts[i.val]'i.isLt, ∀ y ∈ parts[j.val]'j.isLt, x ≤ y

def SameMembership (gs : List (Set Level)) (x y : Level) : Prop :=
  ∀ s ∈ gs, x ∈ s ↔ y ∈ s

def BoundaryNeighbor (dom : Set Level) (gs : List (Set Level)) (ps : Finset Level)
    (q x : Level) : Prop :=
  x ∈ dom ∧ x ∉ ps ∧ q ≠ x ∧ Icc (min q x) (max q x) ⊆ dom ∧
  (∀ z ∈ Ioo (min q x) (max q x), z ∉ ps) ∧ SameMembership gs q x

def OwnedRefinement (dom : Set Level) (gs : List (Set Level)) (ps : Finset Level)
    (parts : List (Set Level)) (owner : Level → Option ℕ) (rightAt : Level → Bool) : Prop :=
  let same := fun x y : Level => ∃ p ∈ parts, x ∈ p ∧ y ∈ p
  OrderedParts parts ∧ listedParts parts = dom ∧
  (∀ q i, owner q = some i ↔ ∃ p, parts[i]? = some p ∧ q ∈ p) ∧
  (∀ p ∈ parts, ∀ x ∈ p, ∀ y ∈ p, SameMembership gs x y ∧
    ∀ z ∈ Ioo x y, z ∉ ps) ∧
  (∀ x ∈ dom, ∀ y ∈ dom, x ≤ y → (∀ z ∈ Icc x y, z ∉ ps) → same x y) ∧
  ∀ q ∈ ps, q ∈ dom →
    let hasLeft := ∃ x, x < q ∧ BoundaryNeighbor dom gs ps q x
    let hasRight := ∃ x, q < x ∧ BoundaryNeighbor dom gs ps q x
    if hasRight ∧ (rightAt q = true ∨ ¬ hasLeft) then
      ∀ x, q < x → BoundaryNeighbor dom gs ps q x → same q x
    else if hasLeft then
      ∀ x, x < q → BoundaryNeighbor dom gs ps q x → same q x
    else {q} ∈ parts

def CutInput (D : Trial) (E : Set Level) (C : CutData) : Prop :=
  E ⊆ C.domain ∧ C.ambient = (freeMeasure D).restrict E ∧
  C.retained = (E ∩ freeSupport D ∩ physicalInterior) \ listedParts C.removed ∧
  C.physicalHull = occupiedHull C.ambient (fun q => (q : ℝ)) ∧
  C.meanHull = occupiedHull C.ambient (expectedSelfOverlap D) ∧
  C.positions = C.nearPositions ∪ C.farPositions ∧ C.nearPositions ⊆ C.counted ∧
  OwnedRefinement C.domain C.generating C.positions C.parts C.owner C.rightAt

def cutOmitted (D : Trial) (C : CutData) : Measure Level :=
  (freeMeasure D).restrict (C.domain \ C.retained)

def scalarNearBand (D : Trial) (i : ℕ) (far : ℝ) : Set Level :=
  varianceMap D '' hardNear D i far

def nearVariation (D : Trial) (I : Set Level) (p : Level) : ℝ :=
  (eVariationOn (rightCurvature D)
    {x : Level | sInf {y : ℝ | ∃ q ∈ I, (q : ℝ) = y} ≤ (x : ℝ) ∧ x ≤ p}).toReal

def variationCell (D : Trial) (I : Set Level) (b : ℝ) (j : ℕ) : Set Level :=
  {p ∈ I | (j : ℝ)*(b/4) ≤ nearVariation D I p ∧
    nearVariation D I p < ((j+1 : ℕ) : ℝ)*(b/4)}

def testedVariationUnion (D : Trial) (I : Set Level) (b : ℝ) : Set Level :=
  {p | ∃ j, p ∈ variationCell D I b j ∧
    ∃ y ∈ variationCell D I b j, b ≤ |rightCurvature D y| ∧ |rightCurvature D y| ≤ 2*b}

def curvatureSelection (D : Trial) (I : Set Level) (H : ℝ) : Set Level :=
  {p | ∃ j, p ∈ variationCell D I H j ∧ ∃ y ∈ variationCell D I H j, 2*H < |rightCurvature D y|}

def SelectedHeightComponent (D : Trial) (I G : Set Level) : Prop :=
  ∃ p ∈ I, D.ρ/8 < imageMultiplier D p - 1 ∧ D.ρ/4 ≤ imageMultiplier D p - 1 ∧
    G = connectedComponentIn (I ∩ {x | D.ρ/8 < imageMultiplier D x - 1}) p

structure BandCutSources where
  farIndices : List ℕ
  baseIndices : List ℕ
  higherIndices : List (ℕ × ℕ)
  heightComponents : List (Set Level)

def CountedFarOn (C : CutData) : Prop :=
  OrderedParts C.farGenerators ∧ OrderedParts C.countedFarGenerators ∧
  (∀ q ∈ C.farPositions, q ∉ C.counted →
    q ∈ physicalInterior ∧ ∃ i j : Fin C.farGenerators.length, i.val+1 = j.val ∧
      upperEnd (C.farGenerators[i.val]'i.isLt) q ∧ lowerEnd (C.farGenerators[j.val]'j.isLt) q) ∧
  ∃ ix : Fin C.farGenerators.length → Fin C.countedFarGenerators.length,
    Monotone ix ∧
    (∀ i j : Fin C.farGenerators.length, i.val+1 = j.val →
      (ix i = ix j ↔ ∃ q ∉ C.counted,
        upperEnd (C.farGenerators[i.val]'i.isLt) q ∧ lowerEnd (C.farGenerators[j.val]'j.isLt) q)) ∧
    ∀ k : Fin C.countedFarGenerators.length, C.countedFarGenerators[k.val]'k.isLt =
      {q | ∃ i : Fin C.farGenerators.length, ix i = k ∧ q ∈ C.farGenerators[i.val]'i.isLt}

def BandCutsOn (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (C : CutData) (S : BandCutSources) : Prop :=
  let H := bottomWidth D.N D.ρ
  let v := bandValue D.s i
  let u := bandScale D.N D.ρ
  let near := hardNear D i K.far
  let A := if middle then middleNear D i K.far else near
  let I := scalarNearBand D i K.far
  let cut := fun p : Set Level => varianceMap D ⁻¹' p
  let high := fun j : ℕ => (2 : ℝ)^j * H
  let nearSources := (if near = ∅ then [] else [near]) ++
    (S.baseIndices.map fun j => cut (variationCell D I H j)) ++
    (S.higherIndices.map fun ij => cut (variationCell D I (high ij.1) ij.2)) ++
    S.heightComponents.map cut
  let physicalCut := fun q : Level => middle = true ∧ (q : ℝ) = 2*K.far*v ∧
    ∃ x ∈ near, ∃ y ∈ near, x < q ∧ q < y
  let curv := curvatureSelection D I H
  let height := listedParts S.heightComponents ∩ (I \ curv)
  CutInput D A C ∧ C.domain = cdfBand D i ∧
  S.farIndices.Nodup ∧ S.baseIndices.Nodup ∧ S.higherIndices.Nodup ∧ S.heightComponents.Nodup ∧
  (∀ m, m ∈ S.farIndices ↔ farMeshShell D i m K.far ≠ ∅) ∧
  (∀ j, j ∈ S.baseIndices ↔ u ≤ v ∧ variationCell D I H j ≠ ∅) ∧
  (∀ ij, ij ∈ S.higherIndices ↔ u ≤ v ∧ 1 ≤ ij.1 ∧
    variationCell D I (high ij.1) ij.2 ≠ ∅ ∧ testedVariationUnion D I (high ij.1) ≠ ∅) ∧
  (∀ G, G ∈ S.heightComponents ↔ u ≤ v ∧ SelectedHeightComponent D I G) ∧
  (u ≤ v → ∀ p ∈ closure I, eVariationOn (rightCurvature D)
    {x : Level | sInf {y : ℝ | ∃ q ∈ I, (q : ℝ) = y} ≤ (x : ℝ) ∧ x ≤ p} < ⊤) ∧
  C.nearGenerators = nearSources ++ (if middle = true ∧ A ≠ ∅ then [A] else []) ∧
  C.farGenerators = S.farIndices.map (fun m => farMeshShell D i m K.far) ∧
  (∀ p ∈ C.generating, MeasurableSet p ∧ IsIntervalPart p) ∧
  (∀ q, q ∈ C.nearPositions ↔
    (∃ p ∈ nearSources, lowerEnd p q ∨ upperEnd p q) ∨
    (q ∈ C.domain ∧ (varianceMap D q : ℝ) = K.far*v) ∨ physicalCut q) ∧
  (∀ q, q ∈ C.farPositions ↔ ∃ p ∈ C.farGenerators, lowerEnd p q ∨ upperEnd p q) ∧
  C.removed = (S.farIndices.map fun m => farShell D i m K.far) ++
    (if v < u then [near] else [cut curv,cut height]) ++
    (if middle then [near \ A] else []) ∧
  cutOmitted D C = (freeMeasure D).restrict (listedParts C.removed) ∧
  CountedFarOn C ∧ (middle = true → C.counted = C.positions)

def AxisThreshold (hull : Set Level) (f : Level → ℝ) (origin width : ℝ) (q : Level) : Prop :=
  q ∈ hull ∧ ∃ k : ℤ,
    let t := origin + (k : ℝ) * width
    f q = t ∧ (∃ x ∈ hull, f x < t) ∧ (∃ y ∈ hull, t < f y) ∧
    ∀ x ∈ hull, f x = t → q ≤ x

def OwnedEnds (intervals : List OwnedInterval) (q : Level) : Prop :=
  ∃ z ∈ intervals, q = z.lo ∨ q = z.hi

def AxisMeshOn (hull : Set Level) (f : Level → ℝ) (origin width : ℝ)
    (cells : List OwnedInterval) : Prop :=
  let cut := fun q => lowerEnd hull q ∨ upperEnd hull q ∨ AxisThreshold hull f origin width q
  0 < width ∧ MonotoneOn f hull ∧
  OrderedParts (cells.map ownedLevels) ∧ listedParts (cells.map ownedLevels) = hull ∧
  (∀ q, OwnedEnds cells q ↔ cut q) ∧
  (∀ q, AxisThreshold hull f origin width q →
    ∃ c ∈ cells, c.lo = q ∧ ∀ x ∈ hull, f x = f q → x ∈ ownedLevels c) ∧
  ∀ c ∈ cells,
    c.ownsLo = true ∧ (c.ownsHi = true ↔ upperEnd hull c.hi) ∧
    (c.lo = c.hi → hull = {c.lo}) ∧
    (∀ q ∈ Ioo c.lo c.hi, ¬ cut q) ∧ f c.hi - f c.lo ≤ width

def OverlayOn (D : Trial) (O : Overlay) : Prop :=
  let hull := {q : Level | (q : ℝ) ∈ O.cuts.physicalHull}
  let T := endpointWidth D.N
  let extra := OwnedEnds (O.physicalMesh ++ O.cdfMesh ++ O.coreSources)
  let dom := O.cuts.domain ∪ hull ∪ listedParts (O.coreSources.map ownedLevels)
  AxisMeshOn hull (fun q => (q : ℝ)) O.physicalOrigin T O.physicalMesh ∧
  AxisMeshOn hull (fun q => cdf D q) O.cdfOrigin T O.cdfMesh ∧
  (∀ q, q ∈ O.positions ↔ q ∈ O.cuts.positions ∨ extra q) ∧
  (∀ q, q ∈ O.counted ↔ q ∈ O.cuts.counted ∨ extra q) ∧
  (∀ q ∈ O.cuts.counted, O.rightAt q = O.cuts.rightAt q) ∧
  OwnedRefinement dom O.generators O.counted O.parts O.owner O.rightAt

def OverlayBounds (D : Trial) (i : ℕ) (O : Overlay) (C p : ℝ) : Prop :=
  let v := bandValue D.s i
  let T := endpointWidth D.N
  (∀ x ∈ O.cuts.physicalHull, ∀ y ∈ O.cuts.physicalHull, |x-y| ≤ C*v) ∧
  (∀ x ∈ O.cuts.meanHull, ∀ y ∈ O.cuts.meanHull, |x-y| ≤ C*v) ∧
  (∀ q : Level, (q : ℝ) ∈ O.cuts.physicalHull → cdf D q ∈ Icc v (2*v)) ∧
  (O.physicalMesh.length : ℝ) ≤ C*(1+v/T) ∧
  (O.cdfMesh.length : ℝ) ≤ C*(1+v/T) ∧
  (overlayCount O : ℝ) ≤ C*(logSize D.N)^p*(1+v/T)

structure ExtractionInput where
  measure : Measure Level
  carrier : Set Level
  carrierBorel : MeasurableSet carrier
  cores : List OwnedInterval
  cuts : CutData
  overlay : Option Overlay
  gapDepth : ℕ

def gapDyad (D : Trial) (i : ℕ) : Set Level :=
  {q | ((2:ℝ)^(i+1))⁻¹ < multiplierGap D q ∧ multiplierGap D q ≤ ((2:ℝ)^i)⁻¹}

def extractionPiece (D : Trial) (E : ExtractionInput) (O : Overlay) (c p g : ℕ) :=
  E.measure.restrict (((E.cores[c]?).map ownedLevels).getD ∅ ∩
    (O.parts[p]?).getD ∅ ∩ gapDyad D g)

def ExtractionDomain (D : Trial) (E : ExtractionInput) (j : ℕ) : Prop :=
  let T := endpointWidth D.N
  E.measure ≤ (freeMeasure D).restrict (cdfBand D j ∩ physicalInterior) ∧
  E.measure.restrict E.carrier = E.measure ∧
  E.carrier ⊆ E.cuts.retained ∩ (cdfBand D j ∩ freeSupport D ∩ physicalInterior) ∧
  (∀ q : Level, E.measure {q} = 0) ∧
  (∀ I ∈ E.cores, MeasurableSet (ownedLevels I)) ∧
  (∀ i k : Fin E.cores.length, i ≠ k →
    Disjoint (ownedLevels (E.cores[i.val]'i.isLt)) (ownedLevels (E.cores[k.val]'k.isLt))) ∧
  E.carrier ⊆ listedParts (E.cores.map ownedLevels) ∧
  E.cuts.ambient univ < ⊤ ∧ E.cuts.ambient.restrict (closure (cdfBand D j)) = E.cuts.ambient ∧
  E.cuts.physicalHull = occupiedHull E.cuts.ambient (fun q => (q : ℝ)) ∧
  E.cuts.meanHull = occupiedHull E.cuts.ambient (expectedSelfOverlap D) ∧
  occupiedHull E.measure (fun q => (q : ℝ)) ⊆ E.cuts.physicalHull ∧
  occupiedHull E.measure (expectedSelfOverlap D) ⊆ E.cuts.meanHull ∧
  (∀ q ∈ E.carrier, ∃ k < E.gapDepth, q ∈ gapDyad D k) ∧
  (∀ q ∈ E.carrier, D.ρ/2 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1) ∧
  (E.overlay = none → E.measure = 0) ∧
  ∀ O, E.overlay = some O →
    O.cuts = E.cuts ∧ OverlayOn D O ∧ (∀ I ∈ E.cores, I ∈ O.coreSources) ∧
    E.carrier ⊆ listedParts O.parts ∧
    ∀ p ∈ O.parts, ∀ x ∈ p, ∀ y ∈ p, x ∈ E.carrier → y ∈ E.carrier →
      |(x : ℝ) - y| ≤ T ∧ |cdf D x - cdf D y| ≤ T

def emptyIndexedTest (depth : ℕ) : IndexedTest := ⟨0,depth,none,[]⟩

def extractIndexed (D : Trial) (E : ExtractionInput) (precision : ℝ) : IndexedTest := by
  classical
  let J := exteriorDepth D.N precision
  match E.overlay with
  | none => exact emptyIndexedTest J
  | some O =>
    let rows : List Rectangle := (List.range E.cores.length).flatMap fun c =>
      (List.range O.parts.length).flatMap fun p =>
        (List.range E.gapDepth).flatMap fun g =>
          let η := extractionPiece D E O c p g
          if hb : 0 < η.real univ then
            (List.range J).map fun k =>
              { core := c
                part := p
                gapBin := g
                rankIndex := k+1
                positiveIndex := by omega
                piece := η
                piecePositive := hb }
          else []
    exact ⟨E.measure,J,some O,rows⟩

def representativeLists (X : IndexedTest) :=
  Measure.pi (fun i : Fin X.pieces.length => representativeLaw (X.pieces[i.val]'i.isLt))

def OrderedParityLists (X : IndexedTest) : Prop :=
  IsProbabilityMeasure (representativeLists X) ∧ ∀ᵐ r ∂representativeLists X,
    ∀ i j : Fin X.pieces.length,
      let A := X.pieces[i.val]'i.isLt
      let B := X.pieces[j.val]'j.isLt
      A.core = B.core → A.gapBin = B.gapBin → A.rankIndex % 2 = B.rankIndex % 2 →
      (A.part < B.part ∨ (A.part = B.part ∧ A.rankIndex < B.rankIndex)) →
      (r i).1 ≤ (r j).2

def ExtractionGeometryStatement : Prop :=
  ∀ (D : Trial) (E : ExtractionInput) (i : ℕ) (K : ℝ),
    2 ≤ D.N → 0 < D.ρ → 0 < K → Measurable (multiplierGap D) →
    (∀ x y : Level, x ≤ y → (freeMeasure D).real (Icc x y) ≤ cdf D y - cdf D x) →
    ExtractionDomain D E i →
    let X := extractIndexed D E K
    let π := orderedTest X
    X.input = E.measure ∧ X.overlay = E.overlay ∧ X.depth = exteriorDepth D.N K ∧
    π.map Prod.snd ≤ E.measure ∧ π.map Prod.fst ≤ (2:ℝ≥0∞) • E.measure ∧
    E.measure.real univ - π.real univ = ((2:ℝ)^X.depth)⁻¹ * E.measure.real univ ∧
    (∀ᵐ z ∂π, z.2 < z.1 ∧ (z.1:ℝ)-(z.2:ℝ) ≤ endpointWidth D.N ∧
      (freeMeasure D).real (Icc z.2 z.1) ≤ endpointWidth D.N ∧
      multiplierGap D z.1 / multiplierGap D z.2 ∈ Icc (1/2:ℝ) 2) ∧
    (∀ w : Level, π.real {z | z.2 ≤ w ∧ w ≤ z.1} ≤ endpointWidth D.N) ∧
    (π = 0 ↔ E.measure = 0) ∧
    (∀ R ∈ X.pieces,
      (rectangleLaw R.piece R.rankIndex).real univ = sliceMass (R.piece.real univ) R.rankIndex ∧
      sliceMass (R.piece.real univ) R.rankIndex ≤ 2 * endpointWidth D.N) ∧
    (∀ O, E.overlay = some O → ∀ c p g : ℕ, c < E.cores.length → p < O.parts.length →
      g < E.gapDepth →
      let η := extractionPiece D E O c p g
      let b := η.real univ
      let residual := rankSlice η (b - b/(2:ℝ)^X.depth) b
      let rows := X.pieces.filter (fun r => decide (r.core = c ∧ r.part = p ∧ r.gapBin = g))
      (rows.map (fun r => (rectangleLaw r.piece r.rankIndex).map Prod.snd)).sum + residual = η ∧
      residual.real univ = b/(2:ℝ)^X.depth) ∧
    (∀ O, E.overlay = some O → O.parts.length ≤ 2 * O.counted.card + 1) ∧
    OrderedParityLists X

def flankPair (η : Measure Level) (k : ℝ) : Measure Level × Measure Level :=
  (windowLaw η 0 k, windowLaw η (η.real univ-k) (η.real univ))

def parentOfCore (p c : Core) : Prop :=
  p.width = 2*c.width ∧ ∃ g : OwnedInterval, p.guarded = some g ∧
    ownedLevels c.cell ⊆ ownedLevels g ∧ ownedLevels g ⊆ ownedLevels p.untrimmed

def finalInterval (h : Hierarchy) (c : Core) : OwnedInterval :=
  if h.guardBottom then c.guarded.getD c.untrimmed else c.untrimmed

def finalCore (h : Hierarchy) (c : Core) : Set Level := ownedLevels (finalInterval h c)

def hierarchySources (h : Hierarchy) : List OwnedInterval :=
  h.formed.flatMap fun l =>
    match l.getLast? with
    | none => []
    | some c => c.untrimmed :: (match c.guarded with | none => [] | some g => [g])

def coreEnds (h : Hierarchy) (c : Core) : Prop :=
  c.untrimmed.lo ∈ h.positions ∧ c.untrimmed.hi ∈ h.positions ∧
  ∀ g, c.guarded = some g → g.lo ∈ h.positions ∧ g.hi ∈ h.positions

end SKUpper
