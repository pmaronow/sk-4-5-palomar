module
public import SKUpper.Definitions.Local.III.ReservedSummands
public import SKUpper.Marked.Partition

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SKUpper
open QuantitativePaper

abbrev ReservedActualLabels (r : ℕ) := Marked.CreationLabels (Level × Level) r

structure ReservedActualTerm (D : Trial) (a : ℝ) (rawError : Bool) (r : ℕ)
    (B : Type) [MeasurableSpace B] where
  occupied : Set (ReservedActualLabels r)
  occupiedMeasurable : MeasurableSet occupied
  strictExterior : ∀ z ∈ occupied, z.1.2 < z.1.1
  tied : Bool
  originalFirst : Bool
  freshPart : OverlapPart
  slot : Fin r
  calculation : (z : occupied) →
    protectedAppendsChoice D (if tied then z.val.1.2 else z.val.1.1) z.val.1.2
  first : (z : occupied) → (calculation z).val.FirstChoice
  second : (z : occupied) → (calculation z).val.SecondChoice (first z)
  retains : (z : occupied) →
    ObservedTreeSample D.N ((calculation z).val.summand (first z) (second z)).arity 3 → B
  ranks : ∀ z : occupied, (first z).creationRanks ++ (second z).creationRanks = List.ofFn z.val.2
  assigned : ∀ z : occupied,
    let X := (calculation z).val.summand (first z) (second z)
    let p := if originalFirst then X.first else X.second
    let f := if originalFirst then X.second else X.first
    let pOrigin := X.history.testedOrigin p
    (pOrigin = .earlier ∨ pOrigin = .later) ∧
    ∃ name, X.history.testedOrigin f = .drawn name (z.val.2 slot)

namespace ReservedActualTerm
variable {D : Trial} {a : ℝ} {rawError : Bool} {r : ℕ}
  {B : Type} [MeasurableSpace B] (P : ReservedActualTerm D a rawError r B)

def moves (z : P.occupied) : Marked.SourceMoves D 4 :=
  let A := (P.calculation z).val
  ⟨A.base, A.first, P.first z, A.second (P.first z), P.second z⟩

def summand (z : P.occupied) := (P.calculation z).val.summand (P.first z) (P.second z)

def freshPair (z : P.occupied) : Fin (P.summand z).arity × Fin (P.summand z).arity :=
  if P.originalFirst then (P.summand z).second else (P.summand z).first

def originalPair (z : P.occupied) : Fin (P.summand z).arity × Fin (P.summand z).arity :=
  if P.originalFirst then (P.summand z).first else (P.summand z).second

def freshPath (z : P.occupied) : List FieldStep :=
  let X := P.summand z
  let G := X.history.original
  let f := P.freshPair z
  commonFieldPath G.tree (G.labels f.1) (G.labels f.2)

def stemMeetPath (z : P.occupied) (leaf : Fin (P.summand z).arity) : List FieldStep :=
  let X := P.summand z
  let G := X.history.original
  commonFieldPath G.tree (G.labels (X.original 0)) (G.labels leaf)

def separatorPath (z : P.occupied) : List FieldStep :=
  let a := P.freshPath z
  let b := P.stemMeetPath z (P.freshPair z).1
  if a.length ≤ b.length then a else b

def separator (z : P.occupied) : TreeAddress (P.summand z).history.vertices :=
  (P.summand z).history.contraction.point (P.separatorPath z)

def onStem (z : P.occupied) : Prop :=
  P.separator z = (P.summand z).history.contraction.point (P.freshPath z)

def outside (z : P.occupied) : ℝ :=
  (if P.tied then 1 else -1) * responseWeight D z.val.1 *
    sourcePrefactor D true * scalarSourceCumulant D (P.summand z) 0 1

def coefficient (z : ReservedActualLabels r) : ℝ :=
  if h : z ∈ P.occupied then P.outside ⟨z,h⟩ * (P.moves ⟨z,h⟩).coefficient else 0

def readout (z : P.occupied) (x : ObservedTreeSample D.N (P.summand z).arity 3) :
    B × ℝ × ℝ :=
  (P.retains z x, reservedReplacementPair (D := D) z.val.1.2 a (P.summand z)
    P.originalFirst P.freshPart rawError x)

def observations (z : ReservedActualLabels r) : Measure (B × ℝ × ℝ) :=
  if h : z ∈ P.occupied then
    (physicalSummandLaw D (P.summand ⟨z,h⟩) 2 3).map (P.readout ⟨z,h⟩)
  else 0

def integrand (z : ReservedActualLabels r) : ℝ :=
  P.coefficient z * (∫ x, x.2.1 * x.2.2 ∂P.observations z)

def variation (π : Measure (Level × Level)) (S : Set (ReservedActualLabels r)) :
    Measure (Level × Level) :=
  let signed : SignedMeasure (ReservedActualLabels r) :=
    (Marked.creationMeasure π D.s r S).withDensityᵥ P.coefficient
  signed.totalVariation.map Prod.fst

def BindsNative (π : Measure (Level × Level)) (S : Set (ReservedActualLabels r)) (u : ℕ)
    (Q : Marked.NativeSourcePiece D (Level × Level) B 4 D.N r u 3 (physicalRow D)) : Prop :=
  Q.base = π ∧ Q.original = id ∧ Q.occupied = S ∧ Q.slot = P.slot ∧
  ∀ y, ∀ _hy : y ∈ S, ∃ hP : y ∈ P.occupied,
    let z : P.occupied := ⟨y,hP⟩
    let X := P.summand z
    let G := X.history.original
    Q.source y = P.moves z ∧ Q.outside y = P.outside z ∧
    (∀ j, (Q.draw y j).val = j.val) ∧
    (∀ k : Fin 3, (Q.path k).val =
      (if k = 0 then X.original 2 else if k = 1 then X.first.1 else X.second.1).val) ∧
    (∀ k : Fin 3, Q.mark y k = if k = 0 then pairMeet G (X.original 2, X.original 3)
      else if k = 1 then pairMeet G X.first else pairMeet G X.second) ∧
    (∃ e : u = X.arity, ∀ x : ObservedTreeSample D.N X.arity 3,
      Q.test y (x.1, x.2.1 ∘ Fin.cast e, x.2.2) = P.readout z x) ∧
    Q.paying.testLaw y = P.observations y

end ReservedActualTerm

end SKUpper
