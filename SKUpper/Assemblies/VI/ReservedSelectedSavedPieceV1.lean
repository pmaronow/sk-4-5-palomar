module
public import SKUpper.Assemblies.VI.ReservedSelectedScheduledRowReadoutV1
public import SKUpper.Assemblies.VI.ReservedSelectedNativeSlotV1
import all SKUpper.Assemblies.VI.ReservedSelectedNativePieceV1

public section
noncomputable section
open MeasureTheory Set

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule
set_option maxHeartbeats 2000000

theorem selectedPieceOnSaved_labelsV1 {D : Trial} {K : Constants D.β} {i : ℕ}
    {E : ExtractionInput} {precision B a : ℝ} {X : IndexedTest} {raw : Bool}
    {ext : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D ext}
    {key : ReservedSourceKeyV2} (R : ReservedPairedSelectedRowV1 paired key)
    (test : ReservedTrialTestV2On D K i E precision X) (saved : ReservedExteriorOn D i X B)
    (law : Measurable (R.readLaw a raw)) (coeff : Measurable R.coefficient) :
    let P := R.toNativePieceOnSaved test saved a raw law coeff
    P.native.occupied = R.occupied ∧ P.native.slot = R.slot := by
  let _ : IsFiniteMeasure (orderedTest X) := saved.2.2.2.2.2.1
  dsimp only [ReservedPairedSelectedRowV1.toNativePieceOnSaved]
  exact ⟨R.toNativePiece_occupied X a raw law coeff _ _, R.toNativePiece_slot X a raw law coeff _ _⟩

theorem selectedPieceOnSaved_of_nativeStratumV1
    {D : Trial} {K : Constants D.β} {i : ℕ} {E : ExtractionInput} {precision B a : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X) (saved : ReservedExteriorOn D i X B)
    {ext : Set (Level × Level)} (ordered : ∀ z ∈ ext, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : AllGeometry choices) (key : ReservedSourceKeyV2)
    (row : RowIndex choices (protectedScheduledFamilyV1 key.tied))
    (hKey : row.shapeKey = (key.first,key.second))
    {S : Set key.Labels} (hS : MeasurableSet S) (hNonempty : S.Nonempty)
    (occupied : S ⊆ (ReservedPairedAppendsV3.ofSelection
      (protectedReuseSelectionOfScheduledV1 choices g) ordered).occupied key)
    (native : ∀ y : S, ∃ hy : y.val.1 ∈ ext,
      shapePoint (⟨y.val.1,ordered y.val.1 hy⟩ : ProtectedExterior) key.first key.second y.val.2 ∈ row.occupied)
    (sides : (M : Marked.SourceMoves D 4) → List (Fin M.second.arity))
    (hSides : ∀ M : Marked.SourceMoves D 4, let X := M.reservedSummand
      (sides M).Nodup ∧ ∀ j ∈ sides M, j ≠ X.original 0 ∧
        j ∈ List.ofFn X.original ++ [X.first.1,X.first.2,X.second.1,X.second.2])
    (hρ : 0 < D.ρ) (rows : RowKernelStatement) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (weight : Measurable (responseWeight D)) (raw : Bool) :
    let A := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
    let T := nativeTemplateSummandV1 row
    ∃ P : ReservedPairedNativePieceV3 D (orderedTest X) a raw A key,
      P.native.occupied = S ∧ (reservedPayingSlotNamesV5 key)[P.native.slot.val]? =
        nativeClassOriginNameV1 (T.history.testedOrigin (if key.originalFirst then T.second else T.first)) := by
  obtain ⟨anchor,hAnchor⟩ := hNonempty
  obtain ⟨hext,hrow⟩ := native ⟨anchor,hAnchor⟩
  obtain ⟨slot,hSlot⟩ := selectedNativeSlot_of_occupiedV1 ordered choices g key row hKey anchor hext
    (occupied hAnchor) hrow
  obtain ⟨R,hOccupied,hRSlot,hCoefficient,hLaw⟩ := selectedReadRow_of_nativeStratumV1
    ordered choices g key row hKey hS ⟨anchor,hAnchor⟩ occupied native slot _ hSlot rfl
    sides hSides hρ rows scalar variance weight
  let P := R.toNativePieceOnSaved test saved a raw (hLaw a raw) hCoefficient
  obtain ⟨hSet,hSlotR⟩ := selectedPieceOnSaved_labelsV1 R test saved (hLaw a raw) hCoefficient
  have eq : P.native.slot = slot := hSlotR.trans hRSlot
  refine ⟨P,hSet.trans hOccupied,?_⟩
  rw [eq]
  exact hSlot

end SKUpper.Route
