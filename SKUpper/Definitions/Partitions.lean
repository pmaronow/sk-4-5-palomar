module
public import SKUpper.Definitions.Selection
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal Classical
namespace SKUpper

def flankCore (cell : OwnedInterval) (η : Measure Level) (k : ℝ) : Set Level :=
  let sides := flankPair η k
  ownedLevels cell ∩ {q | essSup (fun z : Level => (z:ℝ)) sides.1 ≤ (q:ℝ) ∧
    (q:ℝ) ≤ essInf (fun z : Level => (z:ℝ)) sides.2}

def InheritedCore (cell core : OwnedInterval) : Prop :=
  cell.lo ≤ core.lo ∧ core.hi ≤ cell.hi ∧
  core.ownsLo = (if core.lo = cell.lo then cell.ownsLo else true) ∧
  core.ownsHi = (if core.hi = cell.hi then cell.ownsHi else true)

def StrictEnds (cell core : OwnedInterval) (ends : List OwnedInterval) : Prop :=
  ∃ l r : OwnedInterval, ends = [l,r] ∧ InheritedCore cell core ∧
    l.lo = cell.lo ∧ l.hi = core.lo ∧ l.ownsLo = cell.ownsLo ∧ l.ownsHi = false ∧
    r.lo = core.hi ∧ r.hi = cell.hi ∧ r.ownsLo = false ∧ r.ownsHi = cell.ownsHi

def MidpointEnds (cell : OwnedInterval) (ends : List OwnedInterval) : Prop :=
  ∃ l r : OwnedInterval, ends = [l,r] ∧
    l.lo = cell.lo ∧ l.hi = r.lo ∧ r.hi = cell.hi ∧
    (l.hi : ℝ) = ((cell.lo : ℝ) + (cell.hi : ℝ))/2 ∧
    l.ownsLo = cell.ownsLo ∧ l.ownsHi = false ∧
    r.ownsLo = true ∧ r.ownsHi = cell.ownsHi

def WindowCoreOn (η : Measure Level) (cell core : OwnedInterval) (k : ℝ)
    (l r : ProbabilityMeasure Level) (ends : List OwnedInterval) : Prop :=
  0 < k ∧ 2*k < η.real univ ∧ core.lo < core.hi ∧
  ((l : Measure Level),(r : Measure Level)) = flankPair η k ∧
  (core.lo : ℝ) = essSup (fun q : Level => (q : ℝ)) (l : Measure Level) ∧
  (core.hi : ℝ) = essInf (fun q : Level => (q : ℝ)) (r : Measure Level) ∧
  upperEnd (l : Measure Level).support core.lo ∧ lowerEnd (r : Measure Level).support core.hi ∧
  (l : Measure Level).support ∪ (r : Measure Level).support ⊆ Icc cell.lo cell.hi ∧
  ownedLevels core = flankCore cell η k ∧ StrictEnds cell core ends ∧
  η.real (ownedLevels core) ≥ η.real univ - 2*k ∧
  (ends.map (fun p => η.real (ownedLevels p))).sum ≤ 2*k

def HeavyCore (D : Trial) (K : Constants D.β) (i : ℕ) (base : Measure Level) (c : Core) : Prop :=
  let η := base.restrict (ownedLevels c.cell)
  let k := flankMass K.reserveFraction c.width (bandScale D.N D.ρ) (bandValue D.s i)
  ∃ l r : ProbabilityMeasure Level, c.flanks = some (l,r) ∧
    WindowCoreOn η c.cell c.untrimmed k l r c.reserveEnds

def IsHardChild (g c : OwnedInterval) (U : ℝ) : Prop :=
  let grid := {x : ℝ | ∃ j : ℤ, x = (j : ℝ)*U}
  0 < U ∧ g.lo ≤ c.lo ∧ c.lo < c.hi ∧ c.hi ≤ g.hi ∧
  ((c.lo : ℝ) = (g.lo : ℝ) ∨ (c.lo : ℝ) ∈ grid) ∧
  ((c.hi : ℝ) = (g.hi : ℝ) ∨ (c.hi : ℝ) ∈ grid) ∧
  (∀ x ∈ grid, x ∉ Ioo (c.lo : ℝ) (c.hi : ℝ)) ∧ ownedLength c ≤ U ∧
  c.ownsLo = (if c.lo = g.lo then g.ownsLo else true) ∧
  c.ownsHi = (if c.hi = g.hi then g.ownsHi else false)

def HardMeshOn (g : OwnedInterval) (U : ℝ) (m : HardMesh) : Prop :=
  OrderedParts (m.cells.map ownedLevels) ∧
  listedParts (m.cells.map ownedLevels) = ownedLevels g ∧
  ∀ c, c ∈ m.cells ↔ IsHardChild g c U

def HardCoreGuard (c : Core) (w : ℝ) (useGuard : Bool) : Prop :=
  if useGuard then
    0 < w ∧
    if ownedLength c.untrimmed ≤ 2*w then
      c.guarded = none ∧ MidpointEnds c.untrimmed c.guardEnds
    else ∃ g, c.guarded = some g ∧
      (g.lo : ℝ) = (c.untrimmed.lo : ℝ)+w ∧
      (g.hi : ℝ) = (c.untrimmed.hi : ℝ)-w ∧ StrictEnds c.untrimmed g c.guardEnds
  else c.guarded = none ∧ c.guardEnds = []

def hardMeshPayments (m : HardMesh) : List OwnedInterval :=
  (List.ofFn (fun i : Fin m.cells.length =>
    match m.children i with
    | none => [m.cells[i.val]'i.isLt]
    | some c => c.reserveEnds)).flatMap id

def hierarchyPayments (h : Hierarchy) : List OwnedInterval :=
  h.meshes.flatMap hardMeshPayments ++
  h.formed.flatMap fun l => (l.getLast?.map Core.guardEnds).getD []

def PaidOn (base : Measure Level) (kept : Set Level) (pieces : List OwnedInterval)
    (charged : Measure Level) : Prop :=
  (∀ p ∈ pieces, MeasurableSet (ownedLevels p) ∧ Disjoint kept (ownedLevels p)) ∧
  (∀ i j : Fin pieces.length, i ≠ j →
    Disjoint (ownedLevels (pieces[i.val]'i.isLt)) (ownedLevels (pieces[j.val]'j.isLt))) ∧
  charged = base.restrict keptᶜ ∧
  charged = (pieces.map fun p => base.restrict (ownedLevels p)).sum ∧
  charged + base.restrict kept = base

def varianceIntegrand (D : Trial) (q : Level) : ℝ :=
  ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D

def VariancePaidOn (D : Trial) (base charged : Measure Level)
    (pieces : List OwnedInterval) (payment : ℝ) : Prop :=
  Integrable (varianceIntegrand D) base ∧
  (∀ p ∈ pieces, Integrable (varianceIntegrand D) (base.restrict (ownedLevels p))) ∧
  integratedVariance D charged =
    (pieces.map fun p => integratedVariance D (base.restrict (ownedLevels p))).sum ∧
  integratedVariance D charged ≤ payment

def HierarchyOn (D : Trial) (μ : Profile D.s) (h : Hierarchy) (cuts : CutData) : Prop :=
  let base := retainedIncreasing D μ cuts
  let H := bottomWidth D.N D.ρ
  let kept := listedParts (h.bottom.map (finalCore h))
  h.cuts = cuts ∧ (base = 0 ↔ h.root = none) ∧
  (base = 0 → h.formed = [] ∧ h.meshes = [] ∧ h.chain = [] ∧ h.bottom = []) ∧
  h.formed.Nodup ∧ h.meshes.Nodup ∧ h.chain.Nodup ∧
  (∀ root, h.root = some root → root.address = [] ∧ [root] ∈ h.formed) ∧
  (∀ l ∈ h.formed, ∃ root c, h.root = some root ∧ l.head? = some root ∧
    l.getLast? = some c ∧ coreEnds h c ∧
    (l = [root] ∨ ∃ (m : HardMesh) (i : Fin m.cells.length),
      m ∈ h.meshes ∧ m.children i = some c ∧ l = m.parent ++ [c]) ∧
    ∀ (t : ℕ) (p a : Core), l[t]? = some p → l[t+1]? = some a → parentOfCore p a) ∧
  (∀ m ∈ h.meshes, m.parent ∈ h.formed ∧
    ∃ p g, m.parent.getLast? = some p ∧ p.guarded = some g ∧ H < p.width ∧
      HardMeshOn g (p.width/2) m ∧
      ∀ (i : Fin m.cells.length) c, m.children i = some c →
        c.address = p.address ++ [i.val] ∧ c.cell = m.cells[i.val]'i.isLt ∧
        parentOfCore p c ∧ (m.parent ++ [c]) ∈ h.formed) ∧
  (∀ l ∈ h.formed, ∀ p g, l.getLast? = some p → p.guarded = some g → H < p.width →
    ∃! m : HardMesh, m ∈ h.meshes ∧ m.parent = l) ∧
  h.chain.length = h.bottom.length ∧ OrderedParts (h.bottom.map (finalCore h)) ∧
  (∀ (i : ℕ) c, h.bottom[i]? = some c →
    ∃ l ∈ h.formed, h.chain[i]? = some l ∧ l.getLast? = some c ∧ c.width = H ∧
      (if h.guardBottom then ∃ g, c.guarded = some g else c.guarded = none)) ∧
  (∀ l ∈ h.formed, ∀ c, l.getLast? = some c → c.width = H →
    (h.guardBottom = false ∨ ∃ g, c.guarded = some g) →
      ∃ i : ℕ, h.chain[i]? = some l ∧ h.bottom[i]? = some c) ∧
  (∀ q, q ∈ h.positions ↔ OwnedEnds (hierarchySources h) q) ∧
  h.paidPieces = hierarchyPayments h ∧ PaidOn base kept h.paidPieces h.charged

def hardWidthCells (h : Hierarchy) (U : ℝ) : List OwnedInterval :=
  h.meshes.flatMap fun m =>
    if ∃ p, m.parent.getLast? = some p ∧ p.width = 2*U then m.cells else []

def HardFlankBound (D : Trial) (u k : ℝ) (π : ProbabilityMeasure Level) : Prop :=
  (π : Measure Level) ≤ ENNReal.ofReal (1/k) • freeMeasure D ∧
  (π : Measure Level).map (fun q : Level => (q : ℝ)) ≤ ENNReal.ofReal (1/(2*u*k)) • volume ∧
  (π : Measure Level).support ⊆ freeSupport D

def HardFirstBranchOn (D : Trial) (μ : Profile D.s) (cuts : CutData)
    (parents : List ℕ) (payment : ℝ) : Prop :=
  let η := retainedConstant D μ cuts
  let ρ := hardRadius D.N D.ρ
  let ε := rampWeight D.N
  let ranks := firstParentRanks D μ cuts
  let ν := fun j => (ranks j).map (freeQuantile D)
  let sq := fun j (w : ℝ) =>
    ((freeQuantile D w : ℝ) - (blockBounds (atProfile D μ) j).1)^2
  parents.Nodup ∧ (∀ j, j ∈ parents ↔ 0 < (ranks j).real univ) ∧
  η = (parents.map ν).sum ∧
  (∀ j ∈ parents, Integrable (sq j) (ranks j) ∧ Integrable (varianceIntegrand D) (ν j)) ∧
  (parents.map fun j => ∫ w, sq j w ∂(ranks j)).sum ≤ (ρ+ε)^2 ∧
  Integrable (varianceIntegrand D) η ∧
  integratedVariance D η = (parents.map (integratedVariance D ∘ ν)).sum ∧
  integratedVariance D η ≤ payment

def hardFinalCarrier (D : Trial) (μ : Profile D.s) (h : Hierarchy) : Set Level :=
  increasingCarrier D μ h.cuts ∩ listedParts (h.bottom.map (finalCore h))

def hardFinalRanks (D : Trial) (μ : Profile D.s) (h : Hierarchy) : Set ℝ :=
  {w ∈ Ioo 0 (1-D.s) | increasingBlock (atProfile D μ) ⌊w / endpointWidth D.N⌋₊ ∧
    freeQuantile D w ∈ h.cuts.retained ∧
    freeQuantile D w ∈ listedParts (h.bottom.map (finalCore h))}

def HardHierarchyCertificate (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ)
    (guardBottom : Bool) (h : Hierarchy) (cuts : CutData) (E : ExtractionInput)
    (firstPayment payment : ℝ) : Prop :=
  let base := retainedIncreasing D μ cuts
  let H := bottomWidth D.N D.ρ
  let v := bandValue D.s i
  let u := bandScale D.N D.ρ
  let inc := ((freeRanks D.s).restrict {w | increasingBlock (atProfile D μ)
    ⌊w / endpointWidth D.N⌋₊}).map (freeQuantile D)
  let fixed := retainedConstant D μ cuts
  HardTrialAgainst D μ ∧ HardGeometryScaleDomain K D.N D.ρ ∧
  CutInput D (hardNear D i K.far) cuts ∧ cuts.domain = cdfBand D i ∧
  h.guardBottom = guardBottom ∧
  HierarchyOn D μ h cuts ∧
  base ≤ inc ∧ base ≤ (freeMeasure D).restrict (cdfBand D i) ∧
  base.map (fun q : Level => (q : ℝ)) ≤ ENNReal.ofReal (1/(2*u)) • volume ∧
  fixed + base = (freeMeasure D).restrict cuts.retained ∧
  HardFirstBranchOn D μ cuts h.firstParents firstPayment ∧
  E.cuts = cuts ∧ E.cores = h.bottom.map (finalInterval h) ∧
  E.carrier = hardFinalCarrier D μ h ∧ E.carrier = freeQuantile D '' (hardFinalRanks D μ h) ∧
  E.measure = base.restrict (listedParts (h.bottom.map (finalCore h))) ∧
  ExtractionDomain D E i ∧
  (v < u → base = 0 ∧ E.overlay = none) ∧
  (base ≠ 0 → ∃ O, E.overlay = some O) ∧
  (∀ O, E.overlay = some O → O.coreSources = hierarchySources h ∧
    O.physicalOrigin = 0 ∧ O.cdfOrigin = 0) ∧
  VariancePaidOn D base h.charged h.paidPieces payment ∧
  integratedVariance D h.charged = integratedVariance D base - integratedVariance D E.measure ∧
  (∀ root, h.root = some root → v ≥ u ∧ H < v ∧ root.flanks = none ∧ root.reserveEnds = [] ∧
    root.cell = root.untrimmed ∧ root.untrimmed.lo < root.untrimmed.hi ∧
    root.untrimmed.ownsLo = true ∧ root.untrimmed.ownsHi = true ∧
    0 < rootDepth H K.rootFactor v ∧
    root.width = H*(2:ℝ)^(rootDepth H K.rootFactor v) ∧
    H < root.width ∧ K.rootFactor*v ≤ root.width ∧ root.width < 2*K.rootFactor*v ∧
    ownedLength root.untrimmed ≤ K.rootFactor*v ∧
    2*sweepLag K.lagFraction v u 0 < guardWidth K.guardFraction root.width u v ∧
    occupiedHull base (fun q => (q : ℝ)) = Icc (root.untrimmed.lo : ℝ) (root.untrimmed.hi : ℝ) ∧
    ∀ q ∈ Ioo root.untrimmed.lo root.untrimmed.hi, v ≤ cdf D q) ∧
  (∀ l ∈ h.formed, ∀ c, l.getLast? = some c → H ≤ c.width ∧
    HardCoreGuard c (guardWidth K.guardFraction c.width u v)
      (if c.width = H then guardBottom else true)) ∧
  (∀ m ∈ h.meshes, ∀ p, m.parent.getLast? = some p →
    ∀ j : Fin m.cells.length,
      let k := flankMass K.reserveFraction (p.width/2) u v
      let η := base.restrict (ownedLevels (m.cells[j.val]'j.isLt))
      0 < k ∧ if 2*k < η.real univ then
        ∃ c l r, m.children j = some c ∧ HeavyCore D K i base c ∧
          c.flanks = some (l,r) ∧ HardFlankBound D u k l ∧ HardFlankBound D u k r
      else m.children j = none) ∧
  (∀ l ∈ h.formed, ∀ (t j : ℕ) (p c : Core) (a b : ProbabilityMeasure Level), t < j →
    l[t]? = some p → l[j]? = some c → c.flanks = some (a,b) →
    ∃ g : OwnedInterval, p.guarded = some g ∧
      (a : Measure Level).support ∪ (b : Measure Level).support ⊆ Icc g.lo g.hi)

def HardHierarchyBounds (D : Trial) (i : ℕ) (h : Hierarchy) (E : ExtractionInput)
    (firstPayment payment C p : ℝ) : Prop :=
  let T := endpointWidth D.N
  let H := bottomWidth D.N D.ρ
  let v := bandValue D.s i
  let u := bandScale D.N D.ρ
  let M := clockMass D.N D.β D.ρ
  let Q := varianceBudget D.N D.β D.ρ
  let factor := C*(logSize D.N)^p
  (h.firstParents.length : ℝ) ≤ 3+2*v/T ∧
  (∀ U : ℝ, 0 < U → ((hardWidthCells h U).length : ℝ) ≤ C*(1+v/U)) ∧
  (h.positions.card : ℝ) ≤ C*(1+v/H) ∧
  firstPayment ≤ factor*(Q*u^(1/3 : ℝ)+(M*T)⁻¹) ∧ payment ≤ factor*(Q+(M*T)⁻¹) ∧
  ∀ O, E.overlay = some O → OverlayBounds D i O C p

def reserveKept (input : Measure Level) (c : OwnedInterval) (k : ℝ) : Set Level :=
  let η := input.restrict (ownedLevels c)
  if 2*k < η.real univ then flankCore c η k else ∅

structure ReserveCore where
  kept : OwnedInterval
  rankLo : ℝ
  rankHi : ℝ
  flanks : ProbabilityMeasure Level × ProbabilityMeasure Level
  deferredEnds : List OwnedInterval

structure ReserveGrid where
  cells : List OwnedInterval
  heavy : Fin cells.length → Option ReserveCore
  deferredPieces : List OwnedInterval
  deferred : Measure Level

def ReserveGrid.flanks (G : ReserveGrid) (j : Fin G.cells.length) :=
  (G.heavy j).map ReserveCore.flanks

def reserveCores (G : ReserveGrid) : List OwnedInterval :=
  (List.ofFn (fun j : Fin G.cells.length => G.heavy j)).filterMap
    (fun row => row.map ReserveCore.kept)

def reservePayments (G : ReserveGrid) : List OwnedInterval :=
  (List.ofFn (fun j : Fin G.cells.length =>
    match G.heavy j with
    | none => [G.cells[j.val]'j.isLt]
    | some R => R.deferredEnds)).flatMap id

def MiddleMesh (C : CutData) (U : ℝ) (G : ReserveGrid) : Prop :=
  0 < U ∧ (C.ambient = 0 ↔ G.cells = []) ∧
  OrderedParts (G.cells.map ownedLevels) ∧
  listedParts (G.cells.map ownedLevels) = {q : Level | (q : ℝ) ∈ C.physicalHull} ∧
  (C.ambient ≠ 0 → ∃ a b : ℝ, C.physicalHull = Icc a b ∧ a < b ∧ 0 < G.cells.length ∧
    ∀ j : Fin G.cells.length,
      let c := G.cells[j.val]'j.isLt
      (c.lo : ℝ) = a + (j.val : ℝ)*U ∧
      (c.hi : ℝ) = min b (a + ((j.val+1 : ℕ) : ℝ)*U) ∧
      c.lo < c.hi ∧ c.ownsLo = true ∧ (c.ownsHi = true ↔ j.val+1 = G.cells.length))

def MiddleFlankEnergy (D : Trial) (v k : ℝ) (π : ProbabilityMeasure Level) : Prop :=
  let ν := freeMeasure D
  let f := fun q => ((π : Measure Level).rnDeriv ν q).toReal
  let energy := fun q => (f q)^2 / cdf D q
  (π : Measure Level) ≤ ENNReal.ofReal (1/k) • ν ∧ Integrable energy ν ∧
  (∫ q, energy q ∂ν) ≤ 1/(v*k)

def MiddleWindowOn (D : Trial) (A : Set Level) (η : Measure Level)
    (v k : ℝ) (cell : OwnedInterval) (R : ReserveCore) : Prop :=
  let ranks := (freeRanks D.s).restrict {w | freeQuantile D w ∈ A ∩ ownedLevels cell}
  let α := R.rankLo
  let β := R.rankHi
  let l := R.flanks.1
  let r := R.flanks.2
  WindowCoreOn η cell R.kept k l r R.deferredEnds ∧
  0 ≤ α ∧ α < β ∧ β ≤ 1-D.s ∧ ranks = volume.restrict (Ioo α β) ∧
  β - α = η.real univ ∧
  (l : Measure Level) = ENNReal.ofReal (1/k) •
    ((volume.restrict (Ioo α (α+k))).map (freeQuantile D)) ∧
  (r : Measure Level) = ENNReal.ofReal (1/k) •
    ((volume.restrict (Ioo (β-k) β)).map (freeQuantile D)) ∧
  (l : Measure Level).restrict (A ∩ ownedLevels cell) = (l : Measure Level) ∧
  (r : Measure Level).restrict (A ∩ ownedLevels cell) = (r : Measure Level) ∧
  (l : Measure Level).support ∪ (r : Measure Level).support ⊆ freeSupport D ∧
  MiddleFlankEnergy D v k l ∧ MiddleFlankEnergy D v k r

def MiddleReserveCertificate (D : Trial) (K : Constants D.β) (i : ℕ) (C : CutData)
    (G : ReserveGrid) (E : ExtractionInput) (varianceCost : ℝ) : Prop :=
  let A := middleNear D i K.far
  let v := bandValue D.s i
  let H := bottomWidth D.N D.ρ
  let k := reserveMass K.middleFraction (bandScale D.N D.ρ) v H
  let kept := listedParts ((reserveCores G).map ownedLevels)
  CutInput D A C ∧ C.domain = cdfBand D i ∧ E.cuts = C ∧ 0 < k ∧ MiddleMesh C (min v H) G ∧
  E.cores = reserveCores G ∧ E.carrier = C.retained ∩ kept ∧
  E.measure = (C.ambient.restrict kept).restrict C.retained ∧
  (∀ j : Fin G.cells.length,
    let cell := G.cells[j.val]'j.isLt
    let η := C.ambient.restrict (ownedLevels cell)
    if 2*k < η.real univ then
      ∃ R, G.heavy j = some R ∧ MiddleWindowOn D A η v k cell R ∧
        ownedLevels R.kept = reserveKept C.ambient cell k
    else G.heavy j = none) ∧
  (∀ q, OwnedEnds (G.cells ++ reserveCores G) q → (freeMeasure D) {q} = 0) ∧
  G.deferredPieces = reservePayments G ∧ PaidOn C.ambient kept G.deferredPieces G.deferred ∧
  VariancePaidOn D C.ambient G.deferred G.deferredPieces varianceCost

def ReserveOn (D : Trial) (i : ℕ) (K : Constants D.β) (C : CutData)
    (G : ReserveGrid) (E : ExtractionInput) (varianceCost : ℝ) : Prop :=
  MiddleReserveCertificate D K i C G E varianceCost ∧ ExtractionDomain D E i ∧
  ∀ O, E.overlay = some O → O.coreSources = reserveCores G

def MiddleReserveBounds (D : Trial) (i : ℕ) (G : ReserveGrid)
    (varianceCost C p : ℝ) : Prop :=
  let v := bandValue D.s i
  let H := bottomWidth D.N D.ρ
  let n := reserveCount v H
  let M := clockMass D.N D.β D.ρ
  (G.cells.length : ℝ) ≤ C*n ∧
  G.deferred.real univ ≤ C*bandScale D.N D.ρ ∧
  (G.deferredPieces.map ownedLength).sum ≤ C*v ∧
  varianceCost ≤ C*(logSize D.N)^p*(varianceBudget D.N D.β D.ρ+n/(M*v))

end SKUpper
