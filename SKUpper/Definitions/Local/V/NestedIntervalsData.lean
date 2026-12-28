module
public import SKUpper.Definitions.Partitions

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Topology Classical
namespace SKUpper

def NestedIntervalsCutOn (D : Trial) (K : Constants D.β) (i : ℕ) (cuts : CutData)
    (cutC cutP : ℝ) : Prop :=
  let v := bandValue D.s i
  let H := bottomWidth D.N D.ρ
  (∃ S, BandCutsOn D K i false cuts S) ∧
  (∀ q ∈ cuts.retained, D.ρ/2 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1) ∧
  (v < bandScale D.N D.ρ → cuts.retained = ∅) ∧
  (bandScale D.N D.ρ ≤ v →
    (∀ x ∈ cuts.physicalHull, ∀ y ∈ cuts.physicalHull, |x-y| ≤ cutC*v) ∧
    (∀ x ∈ cuts.meanHull, ∀ y ∈ cuts.meanHull, |x-y| ≤ cutC*v) ∧
    (cuts.nearPositions.card : ℝ) ≤ cutC*(1+v/H+v/Real.sqrt D.ρ) ∧
    ((cuts.counted \ cuts.nearPositions).card : ℝ) ≤ cutC*(logSize D.N)^cutP)

def NestedIntervalsCall (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ)
    (cuts : CutData) (cutC cutP : ℝ) : Prop :=
  Standing K D.N ∧ D.ρ ∈ Icc (hardStart D.N) (middleStart D.N K.cutoff) ∧
  HardTrialAgainst D μ ∧ NestedIntervalsCutOn D K i cuts cutC cutP

def NestedIntervalsSavedOn (D : Trial) (μ : Profile D.s) (i : ℕ) (cuts : CutData)
    (saved : Option Overlay) : Prop :=
  ∀ O, saved = some O →
    retainedIncreasing D μ cuts = 0 ∧ bandScale D.N D.ρ ≤ bandValue D.s i ∧
    O.cuts = cuts ∧ O.coreSources = [] ∧ O.physicalOrigin = 0 ∧ O.cdfOrigin = 0 ∧ OverlayOn D O

def HardIncreasingOn (D : Trial) (μ : Profile D.s) (i : ℕ) (cuts : CutData) : Prop :=
  let base := retainedIncreasing D μ cuts
  let u := bandScale D.N D.ρ
  let inc := ((freeRanks D.s).restrict {w | increasingBlock (atProfile D μ)
    ⌊w / endpointWidth D.N⌋₊}).map (freeQuantile D)
  base ≤ inc ∧ base ≤ (freeMeasure D).restrict (cdfBand D i) ∧
  base.map (fun q : Level => (q : ℝ)) ≤ ENNReal.ofReal (1/(2*u)) • volume ∧
  retainedConstant D μ cuts + base = (freeMeasure D).restrict cuts.retained

def HardRootOn (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ)
    (cuts : CutData) (root : Core) : Prop :=
  let H := bottomWidth D.N D.ρ
  let v := bandValue D.s i
  let u := bandScale D.N D.ρ
  v ≥ u ∧ H < v ∧ root.flanks = none ∧ root.reserveEnds = [] ∧
  root.cell = root.untrimmed ∧ root.untrimmed.lo < root.untrimmed.hi ∧
  root.untrimmed.ownsLo = true ∧ root.untrimmed.ownsHi = true ∧
  0 < rootDepth H K.rootFactor v ∧
  root.width = H*(2:ℝ)^(rootDepth H K.rootFactor v) ∧
  H < root.width ∧ K.rootFactor*v ≤ root.width ∧ root.width < 2*K.rootFactor*v ∧
  ownedLength root.untrimmed ≤ K.rootFactor*v ∧
  2*sweepLag K.lagFraction v u 0 < guardWidth K.guardFraction root.width u v ∧
  occupiedHull (retainedIncreasing D μ cuts) (fun q => (q : ℝ)) =
    Icc (root.untrimmed.lo : ℝ) (root.untrimmed.hi : ℝ) ∧
  ∀ q ∈ Ioo root.untrimmed.lo root.untrimmed.hi, v ≤ cdf D q

def HardGuardsOn (D : Trial) (K : Constants D.β) (i : ℕ) (guardBottom : Bool)
    (h : Hierarchy) : Prop :=
  let H := bottomWidth D.N D.ρ
  let v := bandValue D.s i
  let u := bandScale D.N D.ρ
  ∀ l ∈ h.formed, ∀ c, l.getLast? = some c → H ≤ c.width ∧
    HardCoreGuard c (guardWidth K.guardFraction c.width u v)
      (if c.width = H then guardBottom else true)

def HardChildrenOn (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ)
    (cuts : CutData) (h : Hierarchy) : Prop :=
  let base := retainedIncreasing D μ cuts
  let u := bandScale D.N D.ρ
  let v := bandValue D.s i
  ∀ m ∈ h.meshes, ∀ p, m.parent.getLast? = some p →
    ∀ j : Fin m.cells.length,
      let k := flankMass K.reserveFraction (p.width/2) u v
      let η := base.restrict (ownedLevels (m.cells[j.val]'j.isLt))
      0 < k ∧ if 2*k < η.real univ then
        ∃ c, m.children j = some c ∧ HeavyCore D K i base c
      else m.children j = none

def HardHierarchyFormedOn (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ)
    (cuts : CutData) (guardBottom : Bool) (parents : List ℕ) (h : Hierarchy) : Prop :=
  h.firstParents = parents ∧ h.guardBottom = guardBottom ∧ HierarchyOn D μ h cuts ∧
  (∀ root, h.root = some root → HardRootOn D μ K i cuts root) ∧
  HardGuardsOn D K i guardBottom h ∧ HardChildrenOn D μ K i cuts h

def HardHierarchyAncestryOn (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ)
    (cuts : CutData) (h : Hierarchy) : Prop :=
  let base := retainedIncreasing D μ cuts
  let u := bandScale D.N D.ρ
  let v := bandValue D.s i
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

def hardPaymentWidths (h : Hierarchy) : List ℝ :=
  ((h.formed.filterMap fun (l : List Core) => l.getLast?.map Core.width) ++
    (h.meshes.filterMap fun (m : HardMesh) => m.parent.getLast?.map fun (p : Core) => p.width/2)).dedup

def hardLightReserveAt (h : Hierarchy) (U : ℝ) : List OwnedInterval :=
  h.meshes.flatMap fun m =>
    if ∃ p, m.parent.getLast? = some p ∧ p.width = 2*U then hardMeshPayments m else []

def hardGuardsAt (h : Hierarchy) (U : ℝ) : List OwnedInterval :=
  h.formed.flatMap fun l =>
    match l.getLast? with
    | none => []
    | some c => if c.width = U then c.guardEnds else []

def HardHierarchyExpenseGeometryOn (D : Trial) (μ : Profile D.s) (i : ℕ) (cuts : CutData)
    (h : Hierarchy) (C : ℝ) : Prop :=
  let base := retainedIncreasing D μ cuts
  let H := bottomWidth D.N D.ρ
  let u := bandScale D.N D.ρ
  let v := bandValue D.s i
  let widths := hardPaymentWidths h
  let mass := fun p => base.real (ownedLevels p)
  (widths.flatMap fun U => hardLightReserveAt h U ++ hardGuardsAt h U).Perm h.paidPieces ∧
  (widths.length : ℝ) ≤ C*logSize D.N ∧ (widths.map fun U => U⁻¹).sum ≤ 2/H ∧
  (∀ U : ℝ, 0 < U → ((hardWidthCells h U).length : ℝ) ≤ C*(1+v/U)) ∧
  (h.positions.card : ℝ) ≤ C*(1+v/H) ∧
  ∀ U ∈ widths,
    let lr := hardLightReserveAt h U
    let guards := hardGuardsAt h U
    H ≤ U ∧ U ≤ C*v ∧
    ((lr.length + guards.length : ℕ) : ℝ) ≤ C*(1+v/U) ∧
    (lr.map ownedLength).sum ≤ C*v ∧ (lr.map mass).sum ≤ C*u ∧
    (guards.map ownedLength).sum ≤ C*Real.sqrt (v*u) ∧ (guards.map mass).sum ≤ 2*v

def HardHierarchyDeletionOn (D : Trial) (μ : Profile D.s) (i : ℕ) (cuts : CutData)
    (h : Hierarchy) (payment C p : ℝ) : Prop :=
  let base := retainedIncreasing D μ cuts
  let kept := listedParts (h.bottom.map (finalCore h))
  let H := bottomWidth D.N D.ρ
  let T := endpointWidth D.N
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let Q := varianceBudget D.N D.β D.ρ
  VariancePaidOn D base h.charged h.paidPieces payment ∧
  integratedVariance D h.charged = integratedVariance D base - integratedVariance D (base.restrict kept) ∧
  (∀ U : ℝ, 0 < U → ((hardWidthCells h U).length : ℝ) ≤ C*(1+v/U)) ∧
  (h.positions.card : ℝ) ≤ C*(1+v/H) ∧
  payment ≤ C*(logSize D.N)^p*(Q+(M*T)⁻¹)

def HardHierarchyExtractionOn (D : Trial) (μ : Profile D.s) (i : ℕ)
    (cuts : CutData) (h : Hierarchy) (saved : Option Overlay) (E : ExtractionInput)
    (C p : ℝ) : Prop :=
  let base := retainedIncreasing D μ cuts
  E.cuts = cuts ∧ E.cores = h.bottom.map (finalInterval h) ∧
  E.carrier = hardFinalCarrier D μ h ∧ E.carrier = freeQuantile D '' (hardFinalRanks D μ h) ∧
  E.measure = base.restrict (listedParts (h.bottom.map (finalCore h))) ∧
  ExtractionDomain D E i ∧
  (bandValue D.s i < bandScale D.N D.ρ → base = 0 ∧ E.overlay = none) ∧
  (base ≠ 0 → ∃ O, E.overlay = some O) ∧
  (base = 0 → E.overlay = saved) ∧
  (∀ O, E.overlay = some O → O.coreSources = hierarchySources h ∧
    O.physicalOrigin = 0 ∧ O.cdfOrigin = 0) ∧
  (∀ O, E.overlay = some O → OverlayBounds D i O C p)

end SKUpper
