module
public import SKUpper.Definitions.Local.III.ReservedSummands
public import SKUpper.Marked.Partition
public import SKUpper.Marked.SourceBindingV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SKUpper
open QuantitativePaper

structure ReservedMeasuredTypeV2 where
  carrier : Type
  measurable : MeasurableSpace carrier

instance (E : ReservedMeasuredTypeV2) : MeasurableSpace E.carrier := E.measurable

inductive ReservedAddressShape where
  | structural (vertex : ℕ)
  | free (branch : ℕ)
  deriving DecidableEq

def ReservedAddressShape.rankCount : ReservedAddressShape → ℕ
  | .structural _ => 0
  | .free _ => 1

def ReservedAddressShape.read {v : ℕ} (ranks : List ℝ) : ReservedAddressShape → Option (AddressChoice v)
  | .structural i => if hi : i < v + 1 then some (.inl ⟨i, hi⟩) else none
  | .free i => if hi : i < v + 1 then ranks.head?.map (fun w => .inr (⟨i, hi⟩, w)) else none

def ReservedAddressShape.names (a : ReservedAddressShape) (name : ℕ) : List ℕ :=
  match a with
  | .structural _ => []
  | .free _ => [name]

inductive ReservedMoveShape where
  | oldPair (left right : ℕ)
  | oldFresh (old : ℕ) (address : ReservedAddressShape)
  | separate (left right : ReservedAddressShape)
  | same (address : ReservedAddressShape)
  | branch (address : ReservedAddressShape)
  deriving DecidableEq

def ReservedMoveShape.rankCount : ReservedMoveShape → ℕ
  | .oldPair .. => 0
  | .oldFresh _ a | .same a => a.rankCount
  | .separate a b => a.rankCount + b.rankCount
  | .branch a => a.rankCount + 1

def ReservedMoveShape.names (shape : ReservedMoveShape) (name : ℕ) : List ℕ :=
  match shape with
  | .oldPair .. => []
  | .oldFresh _ a | .same a => a.names name
  | .separate a b => a.names name ++ b.names (name + 1)
  | .branch a => a.names name ++ [name + 1]

def ReservedMoveShape.read {v k : ℕ} (ranks : List ℝ) : ReservedMoveShape → Option (WithinMove v k)
  | .oldPair i j => do
    let left ← if hi : i < k then some ⟨i, hi⟩ else none
    let right ← if hj : j < k then some ⟨j, hj⟩ else none
    if h : left ≠ right then some (.oldPair left right h) else none
  | .oldFresh i a => do
    let old ← if hi : i < k then some ⟨i, hi⟩ else none
    return .oldFresh old (← a.read ranks)
  | .separate a b => return .separate (← a.read ranks) (← b.read (ranks.drop a.rankCount))
  | .same a => return .same (← a.read ranks)
  | .branch a => return .branch (← a.read ranks) (← (ranks.drop a.rankCount).head?)

structure ReservedSourceKeyV2 where
  tied : Bool
  first : ReservedMoveShape
  second : ReservedMoveShape
  originalFirst : Bool
  freshPart : OverlapPart
  deriving DecidableEq

def ReservedSourceKeyV2.rankCount (key : ReservedSourceKeyV2) : ℕ :=
  key.first.rankCount + key.second.rankCount

abbrev ReservedSourceKeyV2.Labels (key : ReservedSourceKeyV2) :=
  Marked.CreationLabels (Level × Level) key.rankCount

def ReservedSourceKeyV2.evaluate (key : ReservedSourceKeyV2) (z : Level × Level) : Level × Level :=
  if key.tied then diagonalMap z else z

def ReservedSourceKeyV2.appends (D : Trial) (key : ReservedSourceKeyV2) (z : Level × Level) :
    Option (ConnectedAppends D 4) :=
  let pq := key.evaluate z
  if h : Nonempty (protectedAppendsChoice D pq.1 pq.2) then
    some (Classical.choice h).val
  else none

def ReservedSourceKeyV2.moves (D : Trial) (key : ReservedSourceKeyV2) (y : key.Labels) :
    Option (Marked.SourceMoves D 4) := do
  let A ← key.appends D y.1
  let ranks := List.ofFn y.2
  let first ← key.first.read ranks
  let second ← key.second.read (ranks.drop key.first.rankCount)
  return ⟨A.base, A.first, first, A.second first, second⟩

def Marked.SourceMoves.reservedSummand {D : Trial} (M : Marked.SourceMoves D 4) :
    ConnectedSummand M.base :=
  ⟨M.second.arity, M.second.after, M.second.keep.spin ∘ M.first.keep.spin,
    (M.second.keep.spin M.first.first, M.second.keep.spin M.first.second),
    (M.second.first, M.second.second)⟩

def ReservedSourceKeyV2.outside (D : Trial) (key : ReservedSourceKeyV2) (z : Level × Level)
    (M : Marked.SourceMoves D 4) : ℝ :=
  (if key.tied then 1 else -1) * responseWeight D z * sourcePrefactor D true *
    scalarSourceCumulant D M.reservedSummand 0 1

def ReservedSourceKeyV2.occupied (D : Trial) (key : ReservedSourceKeyV2) : Set key.Labels :=
  {y | y.1.2 ≤ y.1.1 ∧ ∃ M, key.moves D y = some M ∧
    key.outside D y.1 M * M.coefficient ≠ 0 ∧
    let X := M.reservedSummand
    let o := X.history.testedOrigin X.first
    let f := X.history.testedOrigin X.second
    componentClass true o f .prefix .prefix .whole = some 6 ∧
    if key.originalFirst then !isDrawn o else isDrawn o && !isDrawn f}

def ReservedSourceKeyV2.paysAt (D : Trial) (key : ReservedSourceKeyV2) (y : key.Labels)
    (M : Marked.SourceMoves D 4) (slot : Fin key.rankCount) : Prop :=
  let X := M.reservedSummand
  let ab := if key.originalFirst then X.second else X.first
  let names := key.first.names M.base.nextMark ++ key.second.names M.first.after.nextMark
  ∃ label, names[slot.val]? = some label ∧
    X.history.testedOrigin ab = .drawn label (y.2 slot)

def ReservedSourceKeyV2.meet {D : Trial} (key : ReservedSourceKeyV2) (M : Marked.SourceMoves D 4) : Level :=
  let X := M.reservedSummand
  let ab := if key.originalFirst then X.second else X.first
  min (pairMeet X.history.original ab) (pairMeet X.history.original (X.original 0, ab.1))

def reservedSourcePath {D : Trial} (M : Marked.SourceMoves D 4) (i : Fin 3) :
    Fin M.second.arity :=
  let X := M.reservedSummand
  if i = 0 then X.original 2 else if i = 1 then X.first.1 else X.second.1

def reservedSourceMark {D : Trial} (M : Marked.SourceMoves D 4) (i : Fin 3) : Level :=
  let X := M.reservedSummand
  let G := X.history.original
  if i = 0 then pairMeet G (X.original 2, X.original 3)
  else if i = 1 then pairMeet G X.first else pairMeet G X.second

structure ReservedNativePieceV2 (D : Trial) (π : Measure (Level × Level))
    (a : ℝ) (rawError : Bool) (key : ReservedSourceKeyV2) (B : Type) [MeasurableSpace B] where
  arity : ℕ
  native : Marked.NativeSourcePieceV2 D (Level × Level) B 4 D.N key.rankCount arity 3 (physicalRow D)
  base_eq : native.base = π
  original_eq : native.original = id
  occupied_subset : native.occupied ⊆ key.occupied D
  moves_eq : ∀ y ∈ native.occupied, key.moves D y = some (native.source y)
  outside_eq : ∀ y ∈ native.occupied, native.outside y = key.outside D y.1 (native.source y)
  payingSlot : ∀ y ∈ native.occupied, key.paysAt D y (native.source y) native.slot
  allDraws : ∀ y ∈ native.occupied, ∃ h : arity = (native.source y).second.arity,
    native.draw y = Fin.cast h
  paths : ∀ y ∈ native.occupied, native.draw y ∘ native.path = reservedSourcePath (native.source y)
  marks : ∀ y ∈ native.occupied, native.mark y = reservedSourceMark (native.source y)
  retainedSides : (y : key.Labels) → List (Fin (native.source y).second.arity)
  retainedSidesNamed : ∀ y ∈ native.occupied,
    let X := (native.source y).reservedSummand
    (retainedSides y).Nodup ∧ ∀ i ∈ retainedSides y, i ≠ X.original 0 ∧
      i ∈ List.ofFn X.original ++ [X.first.1, X.first.2, X.second.1, X.second.2]
  tests : ∀ y ∈ native.occupied, ∀ x,
    (native.test y (x.1, x.2.1 ∘ native.draw y, x.2.2)).2 =
      reservedReplacementPair (D := D) y.1.2 a (native.source y).reservedSummand
        key.originalFirst key.freshPart rawError x
  measurableCoefficient : Measurable native.paying.coefficient
  integrableCoefficient : Integrable native.paying.coefficient native.paying.law

namespace ReservedNativePieceV2
variable {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
  {key : ReservedSourceKeyV2} {B : Type} [MeasurableSpace B]
  (P : ReservedNativePieceV2 D π a rawError key B)

def price : ℝ :=
  ∫ y, P.native.paying.coefficient y *
    (∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y) ∂P.native.paying.law

def variation : Measure (Level × Level) :=
  let μ : SignedMeasure key.Labels := P.native.paying.law.withDensityᵥ P.native.paying.coefficient
  μ.totalVariation.map Prod.fst

def usesNeitherThermalChild (y : P.native.occupied) : Prop :=
  let X := (P.native.source y).reservedSummand
  let ab := if key.originalFirst then X.second else X.first
  let other := if key.originalFirst then X.first else X.second
  ∀ i ∈ List.ofFn X.original ++ [other.1, other.2], i ≠ ab.1 ∧ i ≠ ab.2

def unusedThermalOn (y : P.native.occupied) : Prop :=
  let M := P.native.source y
  let X := M.reservedSummand
  let G := X.history.original
  let ab := if key.originalFirst then X.second else X.first
  let w : Fin 3 := if key.originalFirst then 2 else 1
  let q := pairMeet G ab
  let Ω := ObservedTreeSample D.N X.arity 3
  let μ := physicalSummandLaw D X 2 3
  let O := fun x : Ω => overlap D.N (x.2.1 ab.1) (x.2.1 ab.2)
  let S := fun x : Ω => enteringSelf D q x.1 (x.2.2 w)
  ∀ stem : Fin X.arity,
    pairMeet G (stem, ab.1) ≤ q → pairMeet G (stem, ab.2) ≤ q →
    stem ≠ ab.1 → stem ≠ ab.2 →
    let retained := MeasurableSpace.comap (fun x : Ω => (x.1, x.2.1 stem, x.2.2 w)) inferInstance
    retained ≤ (inferInstance : MeasurableSpace Ω) ∧ Integrable O μ ∧ Integrable S μ ∧
    μ[O | retained] =ᵐ[μ] S ∧ μ[(fun x => O x - S x) | retained] =ᵐ[μ] 0

end ReservedNativePieceV2

structure ReservedNativeCoverPieceV2 (D : Trial) (π : Measure (Level × Level)) (a : ℝ)
    (rawError : Bool) where
  key : ReservedSourceKeyV2
  B : ReservedMeasuredTypeV2
  term : ReservedNativePieceV2 D π a rawError key B.carrier

def ReservedSourcePartitionV2 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {n : ℕ}
    (exterior : Set (Level × Level))
    (pieces : Fin n → ReservedNativeCoverPieceV2 D π a rawError) : Prop :=
  ∀ key : ReservedSourceKeyV2,
    ∃ partition : Marked.CreationPartition (key.occupied D ∩ Prod.fst ⁻¹' exterior) n,
      ∀ j, if h : (pieces j).key = key then
        partition.piece j = h ▸ (pieces j).term.native.occupied
      else partition.piece j = ∅

theorem reservedSourcePartitionV2_empty {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {exterior : Set (Level × Level)}
    {pieces : Fin 0 → ReservedNativeCoverPieceV2 D π a rawError}
    (h : ReservedSourcePartitionV2 exterior pieces) (key : ReservedSourceKeyV2) :
    key.occupied D ∩ Prod.fst ⁻¹' exterior = ∅ := by
  obtain ⟨partition, _⟩ := h key
  exact partition.empty_cover

end SKUpper
