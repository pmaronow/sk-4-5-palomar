module
public import SKUpper.Statements.VI.ReservedExteriorAnalyticV4

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace SKUpper

inductive ReservedClassReadoutV5
  | strictFour | strictSeven | tiedSeven

def ReservedClassReadoutV5.tied : ReservedClassReadoutV5 → Bool
  | .tiedSeven => true
  | _ => false

def ReservedClassReadoutV5.classNumber : ReservedClassReadoutV5 → Fin 13
  | .strictFour => 3
  | _ => 6

def ReservedClassReadoutV5.reference (r : ReservedClassReadoutV5) (D : Trial)
    (z : Level × Level) : ℝ :=
  componentClassValue D (if r.tied then z.2 else z.1) z.2 r.classNumber

def reservedClassExteriorV5 : Set (Level × Level) :=
  {z | 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1}

structure ReservedClassRankKeyV5 where
  first : ReservedMoveShape
  second : ReservedMoveShape
  leftPart : OverlapPart
  rightPart : OverlapPart
  protectedPart : ProtectedPart

def ReservedClassRankKeyV5.sourceKey (k : ReservedClassRankKeyV5)
    (r : ReservedClassReadoutV5) : ReservedSourceKeyV2 :=
  ⟨r.tied, k.first, k.second, true, .prefix⟩

abbrev ReservedClassRankKeyV5.Labels (k : ReservedClassRankKeyV5) (r : ReservedClassReadoutV5) :=
  (k.sourceKey r).Labels

def ReservedClassRankKeyV5.occupied {D : Trial}
    (P : ReservedPairedAppendsV3 D reservedClassExteriorV5)
    (r : ReservedClassReadoutV5) (k : ReservedClassRankKeyV5) : Set (k.Labels r) :=
  {y | ∃ M, P.moves (k.sourceKey r) y = some M ∧ M.coefficient ≠ 0 ∧
    let X := M.reservedSummand
    componentClass (!r.tied) (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
      k.leftPart k.rightPart k.protectedPart = some r.classNumber}

structure ReservedClassRankRowV5 (D : Trial) (P : ReservedPairedAppendsV3 D reservedClassExteriorV5)
    (r : ReservedClassReadoutV5) where
  key : ReservedClassRankKeyV5
  domain : Set (key.Labels r)
  domainBorel : MeasurableSet domain
  occupied : domain ⊆ key.occupied P r
  source : domain → Marked.SourceMoves D 4
  source_eq : ∀ y : domain, P.moves (key.sourceKey r) y.val = some (source y)
  measurableCoefficient : Measurable (fun y : domain => (source y).coefficient)
  measurableScalar : Measurable (fun y : domain =>
    scalarSourceCumulant D (source y).reservedSummand 0 1)
  measurablePhysical : Measurable (fun y : domain =>
    physicalComponentMoment (D := D) y.val.1.2 (source y).reservedSummand
      key.leftPart key.rightPart key.protectedPart)

namespace ReservedClassRankRowV5

variable {D : Trial} {P : ReservedPairedAppendsV3 D reservedClassExteriorV5}
  {r : ReservedClassReadoutV5} (row : ReservedClassRankRowV5 D P r)

def integrand (y : row.key.Labels r) : ℝ :=
  if h : y ∈ row.domain then
    let M := row.source ⟨y,h⟩
    sourcePrefactor D true * M.coefficient * scalarSourceCumulant D M.reservedSummand 0 1 *
      physicalComponentMoment (D := D) y.1.2 M.reservedSummand
        row.key.leftPart row.key.rightPart row.key.protectedPart
  else 0

def rankIntegral (z : Level × Level) : ℝ :=
  ∫ w, row.integrand (z,w) ∂Measure.pi (fun _ : Fin (row.key.sourceKey r).rankCount => freeRanks D.s)

end ReservedClassRankRowV5

def reservedPairedClassReadoutV5 {D : Trial}
    (P : ReservedPairedAppendsV3 D reservedClassExteriorV5)
    (r : ReservedClassReadoutV5) (z : Level × Level) : ℝ :=
  if h : z ∈ reservedClassExteriorV5 then
    componentClassValueWith D z.2 (P.appends r.tied ⟨z,h⟩) (!r.tied) r.classNumber
  else 0

structure ReservedClassRankChartsV5 (D : Trial) (π : Measure (Level × Level))
    (P : ReservedPairedAppendsV3 D reservedClassExteriorV5) where
  count : ReservedClassReadoutV5 → ℕ
  row : ∀ r, Fin (count r) → ReservedClassRankRowV5 D P r
  partition : ∀ r (key : ReservedClassRankKeyV5),
    ∃ part : Marked.CreationPartition (key.occupied P r) (count r),
      ∀ j, if h : (row r j).key = key then
        part.piece j = h ▸ (row r j).domain
      else part.piece j = ∅
  exhausted : ∀ r, ∀ᵐ z ∂π,
    reservedPairedClassReadoutV5 P r z = ∑ j, (row r j).rankIntegral z

def ReservedClassReadoutChartCoverV5Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) i E precision X,
    ReservedTrialTestV2On D K i E precision X → orderedTest X ≠ 0 →
    ∀ B : ℝ, ReservedExteriorOn D i X B →
      ∃ P : ReservedPairedAppendsV3 D reservedClassExteriorV5,
        Nonempty (ReservedClassRankChartsV5 D (orderedTest X) P)

def ReservedClassReadoutChoiceAgreementV5Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) i E precision X,
    ReservedTrialTestV2On D K i E precision X → orderedTest X ≠ 0 →
    ∀ B : ℝ, ReservedExteriorOn D i X B →
    ∀ (P : ReservedPairedAppendsV3 D reservedClassExteriorV5),
      ReservedClassRankChartsV5 D (orderedTest X) P →
      ∀ r, (r.reference D) =ᵐ[orderedTest X] reservedPairedClassReadoutV5 P r

end SKUpper
