module
public import SKUpper.Definitions.Local.VI.ReservedRawSourceV2
public import SKUpper.MarkedAdapters.ProtectedSourceChoicesV2

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
namespace SKUpper
open QuantitativePaper

structure ReservedPairedAppendsV3 (D : Trial) (exterior : Set (Level × Level)) where
  ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1
  strict : (z : exterior) → protectedAppendsChoice D z.val.1 z.val.2
  tied : (z : exterior) → protectedAppendsChoice D z.val.2 z.val.2
  collapse : (z : exterior) → ExteriorCollapse z.val.1 z.val.2
    (strict z).val.base (tied z).val.base
  spin_eq : ∀ z i, (collapse z).spin i = i

theorem reservedPairedAppendsV3_of_realized (D : Trial) (exterior : Set (Level × Level))
    (ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices) :
    Nonempty (ReservedPairedAppendsV3 D exterior) := by
  have hp (z : exterior) :
      ∃ A : protectedAppendsChoice D z.val.1 z.val.2, ∃ B : protectedAppendsChoice D z.val.2 z.val.2,
        ∃ C : ExteriorCollapse z.val.1 z.val.2 A.val.base B.val.base, ∀ i, C.spin i = i :=
    let h := ordered z.val z.property
    Marked.strictTiedProtectedChoicesV2 D h.1 h.2.1 h.2.2 choices realized
  choose A B C same using hp
  exact ⟨⟨ordered, A, B, C, same⟩⟩

namespace ReservedPairedAppendsV3
variable {D : Trial} {exterior : Set (Level × Level)} (P : ReservedPairedAppendsV3 D exterior)

def appends (tied : Bool) (z : exterior) : ConnectedAppends D 4 :=
  if tied then (P.tied z).val else (P.strict z).val

def moves (key : ReservedSourceKeyV2) (y : key.Labels) : Option (Marked.SourceMoves D 4) :=
  if h : y.1 ∈ exterior then do
    let A := P.appends key.tied ⟨y.1, h⟩
    let ranks := List.ofFn y.2
    let u ← key.first.read ranks
    let v ← key.second.read (ranks.drop key.first.rankCount)
    return ⟨A.base, A.first, u, A.second u, v⟩
  else none

def occupied (key : ReservedSourceKeyV2) : Set key.Labels :=
  {y | y.1 ∈ exterior ∧ ∃ M, P.moves key y = some M ∧
    key.outside D y.1 M * M.coefficient ≠ 0 ∧
    let X := M.reservedSummand
    let o := X.history.testedOrigin X.first
    let f := X.history.testedOrigin X.second
    componentClass true o f .prefix .prefix .whole = some 6 ∧
    if key.originalFirst then !isDrawn o else isDrawn o && !isDrawn f}

end ReservedPairedAppendsV3

structure ReservedPairedNativePieceV3 (D : Trial) (π : Measure (Level × Level))
    (a : ℝ) (rawError : Bool) {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (key : ReservedSourceKeyV2) where
  arity : ℕ
  native : Marked.NativeSourcePieceV2 D (Level × Level) PUnit 4 D.N key.rankCount arity 3 (physicalRow D)
  base_eq : native.base = π
  original_eq : native.original = id
  occupied_subset : native.occupied ⊆ paired.occupied key
  moves_eq : ∀ y ∈ native.occupied, paired.moves key y = some (native.source y)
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

namespace ReservedPairedNativePieceV3
variable {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
  {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
  {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a rawError paired key)

def price : ℝ :=
  ∫ y, P.native.paying.coefficient y *
    (∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y) ∂P.native.paying.law

def variation : Measure (Level × Level) :=
  let μ : SignedMeasure key.Labels := P.native.paying.law.withDensityᵥ P.native.paying.coefficient
  μ.totalVariation.map Prod.fst

end ReservedPairedNativePieceV3

structure ReservedPairedNativeCoverPieceV3 (D : Trial) (π : Measure (Level × Level)) (a : ℝ)
    (rawError : Bool) {exterior : Set (Level × Level)} (paired : ReservedPairedAppendsV3 D exterior) where
  key : ReservedSourceKeyV2
  term : ReservedPairedNativePieceV3 D π a rawError paired key

def ReservedPairedSourcePartitionV3 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {n : ℕ} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior)
    (pieces : Fin n → ReservedPairedNativeCoverPieceV3 D π a rawError paired) : Prop :=
  ∀ key, ∃ partition : Marked.CreationPartition (paired.occupied key) n,
    ∀ j, if h : (pieces j).key = key then
      partition.piece j = h ▸ (pieces j).term.native.occupied
    else partition.piece j = ∅

structure ReservedPairedRawSourceV3 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a rawError paired key) (B : Type) [MeasurableSpace B] where
  observe : (y : key.Labels) → RepresentativeNativeSample D.N (P.native.rawTree y) → B
  observeMeasurable : ∀ y ∈ P.native.occupied, Measurable (observe y)
  measurableLaw : Measurable (Marked.rawSourceObservationLaw P.native observe)

namespace ReservedPairedRawSourceV3

variable {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
  {rawError : Bool} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
  {key : ReservedSourceKeyV2} {P : ReservedPairedNativePieceV3 D π a rawError paired key} {B : Type} [MeasurableSpace B]
  (S : ReservedPairedRawSourceV3 P B)

def native : Marked.RawNativeSourcePiece D (Level × Level) B 4 D.N key.rankCount P.arity 3
    (physicalRow D) :=
  ⟨P.native, S.observe, S.observeMeasurable, S.measurableLaw⟩

theorem testProduct_integral {y : key.Labels} (hy : y ∈ P.native.occupied) :
    (∫ x, x.2.1 * x.2.2 ∂S.native.paying.testLaw y) =
      ∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y := by
  change _ = ∫ x, x.2.1 * x.2.2 ∂S.native.finite.paying.testLaw y
  rw [← S.native.finite_test_projection hy]
  have hproj : Measurable (fun x : B × ℝ × ℝ => (PUnit.unit, x.2)) :=
    measurable_const.prodMk measurable_snd
  have htest : Measurable (fun x : PUnit × ℝ × ℝ => x.2.1 * x.2.2) :=
    measurable_snd.fst.mul measurable_snd.snd
  exact (integral_map hproj.aemeasurable htest.aestronglyMeasurable).symm

theorem price_eq :
    (∫ y, S.native.paying.coefficient y *
      (∫ x, x.2.1 * x.2.2 ∂S.native.paying.testLaw y) ∂S.native.paying.law) = P.price := by
  change (∫ y, P.native.paying.coefficient y *
      (∫ x, x.2.1 * x.2.2 ∂S.native.paying.testLaw y) ∂P.native.paying.law) = _
  unfold ReservedPairedNativePieceV3.price
  apply integral_congr_ae
  have hocc : ∀ᵐ y ∂P.native.paying.law, y ∈ P.native.occupied :=
    ae_restrict_mem P.native.occupiedMeasurable
  filter_upwards [hocc] with y hy
  rw [S.testProduct_integral hy]

end ReservedPairedRawSourceV3

end SKUpper
