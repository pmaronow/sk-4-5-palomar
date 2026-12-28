module
public import SKUpper.Statements.VI.ReservedClassReadoutV5

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace SKUpper
open FourPapersCommon

structure ReservedClassScheduleRowV6 (D : Trial) (P : ReservedPairedAppendsV3 D reservedClassExteriorV5)
    (r : ReservedClassReadoutV5) where
  key : ReservedClassRankKeyV5
  domain : Set (key.Labels r)
  source : domain → Marked.SourceMoves D 4
  source_eq : ∀ y : domain, P.moves (key.sourceKey r) y.val = some (source y)
  measurableCoefficient : Measurable (fun y : domain => (source y).coefficient)
  arity : ℕ
  depth : ℕ
  tree : FiniteTerminalGenealogy depth
  labels : Fin arity ≃ SpinAddress tree
  original : Fin 4 → Fin arity
  first : Fin arity × Fin arity
  second : Fin arity × Fin arity
  time : domain → ℕ → Level
  measured : ∀ j, Measurable (fun y => time y j)
  valid : ∀ y, Antitone (time y) ∧ time y 0 = 1 ∧ time y depth = 0
  actual : ∀ y : domain, let X := (source y).reservedSummand
    ∃ h : X.arity = arity,
      (cast (congrArg OriginalTree h) X.history.original : OriginalTree arity) =
        ⟨depth,tree,time y,valid y,labels⟩ ∧
      (∀ i, Fin.cast h (X.original i) = original i) ∧
      (Fin.cast h X.first.1, Fin.cast h X.first.2) = first ∧
      (Fin.cast h X.second.1, Fin.cast h X.second.2) = second

namespace ReservedClassScheduleRowV6

variable {D : Trial} {P : ReservedPairedAppendsV3 D reservedClassExteriorV5}
  {r : ReservedClassReadoutV5} (row : ReservedClassScheduleRowV6 D P r)

def integrand (y : row.key.Labels r) : ℝ :=
  if h : y ∈ row.domain then
    let M := row.source ⟨y,h⟩
    sourcePrefactor D true * M.coefficient * scalarSourceCumulant D M.reservedSummand 0 1 *
      physicalComponentMoment (D := D) y.1.2 M.reservedSummand
        row.key.leftPart row.key.rightPart row.key.protectedPart
  else 0

def rankIntegral (z : Level × Level) : ℝ :=
  ∫ w, row.integrand (z,w) ∂Measure.pi (fun _ : Fin (row.key.sourceKey r).rankCount => freeRanks D.s)

end ReservedClassScheduleRowV6

structure ReservedClassScheduleChartsV6 (D : Trial)
    (P : ReservedPairedAppendsV3 D reservedClassExteriorV5) where
  count : ReservedClassReadoutV5 → ℕ
  row : ∀ r, Fin (count r) → ReservedClassScheduleRowV6 D P r
  partition : ∀ r (key : ReservedClassRankKeyV5),
    ∃ part : Marked.CreationPartition (key.occupied P r) (count r),
      ∀ j, if h : (row r j).key = key then part.piece j = h ▸ (row r j).domain
      else part.piece j = ∅

namespace ReservedClassScheduleChartsV6

variable {D : Trial} {P : ReservedPairedAppendsV3 D reservedClassExteriorV5}
  (charts : ReservedClassScheduleChartsV6 D P)

def Exhausted (π : Measure (Level × Level)) : Prop :=
  ∀ r, ∀ᵐ z ∂π, reservedPairedClassReadoutV5 P r z = ∑ j, (charts.row r j).rankIntegral z

end ReservedClassScheduleChartsV6

def ReservedClassReadoutScheduleGeometryV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) i E precision X,
    ReservedTrialTestV2On D K i E precision X → orderedTest X ≠ 0 →
    ∀ B : ℝ, ReservedExteriorOn D i X B →
      ∃ P : ReservedPairedAppendsV3 D reservedClassExteriorV5,
        Nonempty (ReservedClassScheduleChartsV6 D P)

def ReservedClassReadoutScheduleExhaustionV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) i E precision X,
    ReservedTrialTestV2On D K i E precision X → orderedTest X ≠ 0 →
    ∀ B : ℝ, ReservedExteriorOn D i X B →
    ∀ (P : ReservedPairedAppendsV3 D reservedClassExteriorV5)
      (charts : ReservedClassScheduleChartsV6 D P),
      charts.Exhausted (orderedTest X)

end SKUpper
