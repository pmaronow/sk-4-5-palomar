module
public import SKUpper.Native.RowDictionary
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal Classical
namespace SKUpper

inductive ReservedCopy
  | strict
  | tied
  deriving DecidableEq

def reservedMarks (copy : ReservedCopy) (z : Level × Level) : Level × Level :=
  match copy with
  | .strict => z
  | .tied => diagonalMap z

def reservedPhysicalLaw (D : Trial) (copy : ReservedCopy) (z : Level × Level) :=
  let pq := reservedMarks copy z
  rawLaw (physicalRow D) (protectedSchedule pq.1 pq.2) protectedTree

def reservedExteriorWeight (D : Trial) (z : Level × Level) : ℝ :=
  D.ρ / multiplierGap D z.2

def reservedWeightedExterior (D : Trial) (X : IndexedTest) : Measure (Level × Level) :=
  (orderedTest X).withDensity (fun z => ENNReal.ofReal (reservedExteriorWeight D z))

def ReservedExteriorOn (D : Trial) (i : ℕ) (X : IndexedTest) (C : ℝ) : Prop :=
  let π := orderedTest X
  let η := X.input
  let ν := (freeMeasure D).restrict (cdfBand D i ∩ physicalInterior)
  let v := bandValue D.s i
  let weighted := reservedWeightedExterior D X
  0 < C ∧ 0 < v ∧ 0 < π.real univ ∧ π.real univ ≤ 2*v ∧ η ≤ ν ∧
  IsFiniteMeasure π ∧ Measurable (reservedExteriorWeight D) ∧
  (∀ᵐ z ∂π, z.2 < z.1 ∧ z.1 ∈ freeSupport D ∧ z.2 ∈ freeSupport D ∧
    z.1 ∈ physicalInterior ∧ z.2 ∈ physicalInterior ∧
    (varianceMap D z.2 : ℝ) ≤ C*v ∧
    0 < reservedExteriorWeight D z ∧ reservedExteriorWeight D z ≤ 2) ∧
  π.map Prod.snd ≤ η ∧ π.map Prod.fst ≤ (2:ℝ≥0∞) • η ∧
  weighted ≤ (2:ℝ≥0∞) • π ∧ weighted.map Prod.snd ≤ (2:ℝ≥0∞) • η ∧
  weighted.map Prod.fst ≤ (4:ℝ≥0∞) • η ∧
  ((weighted.map diagonalMap).map Prod.snd) ≤ (2:ℝ≥0∞) • η ∧
  ((weighted.map diagonalMap).map Prod.fst) ≤ (2:ℝ≥0∞) • η ∧
  ∀ᵐ z ∂π, ∀ copy : ReservedCopy, IsProbabilityMeasure (reservedPhysicalLaw D copy z)

def ReservedOccurrenceOn (D : Trial) (i : ℕ) (X : IndexedTest) (copy : ReservedCopy)
    (C : ℝ) (selectors : Option ℕ → ℕ → List (SignedMeasure (Level × Level))) : Prop :=
  let π := orderedTest X
  let ν := (freeMeasure D).restrict (cdfBand D i)
  ∀ depth j,
    let η := occurrenceVariation (selectors depth j)
    let ζ := η.map (reservedMarks copy)
    η ≤ ENNReal.ofReal C • π ∧
    ζ.map Prod.snd ≤ ENNReal.ofReal C • ν ∧ ζ.map Prod.fst ≤ ENNReal.ofReal C • ν

def reservedOverrunNorm (D : Trial) (a : ℝ) (z : Level × Level) : ℝ :=
  Real.sqrt (∫ y, (max 0 (|centeredSelf D z.1 y|-2*|centeredSelf D z.2 y|-a))^2
    ∂physicalLaw D)

def ReservedRadiusOn (D : Trial) (X : IndexedTest) (a : ℝ) : Prop :=
  endpointWidth D.N ≤ a ∧
  (∀ q : Level, reservedOverrunNorm D a (q,q) = 0) ∧
  (∀ (v C : ℝ) (families : List (SignedMeasure (Level × Level))),
    0 ≤ C → (orderedTest X).real univ ≤ 2*v →
    occurrenceVariation families ≤ ENNReal.ofReal C • orderedTest X →
    Integrable (reservedOverrunNorm D a) (orderedTest X) →
    (families.map (fun μ => ∫ z, reservedOverrunNorm D a z ∂μ.totalVariation)).sum ≤
      C*Real.sqrt (2*v*orderedOverflow D (orderedTest X) a))

def ReservedCertificateOn (D : Trial) (i : ℕ) (X : IndexedTest) : Prop :=
  ∃ C : ℝ, ReservedExteriorOn D i X C ∧
    ∀ a : ℝ, endpointWidth D.N ≤ a → ReservedRadiusOn D X a

end SKUpper
