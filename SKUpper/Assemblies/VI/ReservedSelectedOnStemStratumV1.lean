module
public import SKUpper.Assemblies.VI.ReservedSelectedRawJointStratumV1
public import SKUpper.Assemblies.VI.ReservedSelectedOnStemPieceV1
import all SKUpper.Assemblies.VI.ReservedPayingSlotAssignmentV5
import all SKUpper.Assemblies.VI.ReservedSelectedRawJointStratumV1
import all SKUpper.Assemblies.VI.ReservedSelectedOnStemPieceV1

public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule
set_option maxHeartbeats 2000000

def selectedStratumRankCoefficientV1 {D : Trial} {ext : Set (Level × Level)}
    (A : ReservedPairedAppendsV3 D ext) (key : ReservedSourceKeyV2) (slot : Fin key.rankCount)
    (S : Set key.Labels) (x : SelectedPayingBase slot) (w : ℝ) : ℝ :=
  if (x,w) ∈ selectedPayingOrderPiece slot D.s S then
    let y := selectedPayingJoin slot (x,w)
    match A.moves key y with
    | some M => key.outside D y.1 M * M.coefficient
    | none => 0
  else 0

private theorem pieceRankCoefficient_eq_stratum {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {ext : Set (Level × Level)} {A : ReservedPairedAppendsV3 D ext} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false A key) :
    selectedPrefixCoefficientV1 P =
      selectedStratumRankCoefficientV1 A key P.native.slot P.native.occupied := by
  funext x w
  unfold selectedPrefixCoefficientV1 selectedStratumRankCoefficientV1
  split
  next hy =>
    let y := selectedPayingJoin P.native.slot (x,w)
    have hOcc : y ∈ P.native.occupied := hy.1
    change P.native.paying.coefficient y =
      (match A.moves key y with
      | some M => key.outside D y.1 M * M.coefficient
      | none => 0)
    rw [P.moves_eq y hOcc]
    change P.native.outside y * (P.native.source y).coefficient = _
    rw [P.outside_eq y hOcc]
  next hn => rfl

private theorem slot_from_name_unique (key : ReservedSourceKeyV2) :
    Function.Injective (fun i : Fin key.rankCount => (reservedPayingSlotNamesV5 key)[i.val]?) := by
  intro i j equal
  have hi : i.val < (reservedPayingSlotNamesV5 key).length := by
    rw [reservedPayingSlotNames_lengthV5]
    exact i.isLt
  exact Fin.ext ((reservedPayingSlotNames_nodupV5 key).eq_of_getElem?_eq hi equal)

theorem selectedOnStemPiece_of_nativeStratumV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {i J : ℕ} {E : ExtractionInput} {precision a C V B : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X)
    (saved : ReservedExteriorOn D i X B) (hC : 1 ≤ C)
    {ext : Set (Level × Level)} (ordered : ∀ z ∈ ext, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : AllGeometry choices) (key : ReservedSourceKeyV2)
    (row : RowIndex choices (protectedScheduledFamilyV1 key.tied))
    (hKey : row.shapeKey = (key.first,key.second))
    {S : Set key.Labels} (hS : MeasurableSet S) (hNonempty : S.Nonempty)
    (occupied : S ⊆ (ReservedPairedAppendsV3.ofSelection
      (protectedReuseSelectionOfScheduledV1 choices g) ordered).occupied key)
    (native : ∀ y : S, ∃ hy : y.val.1 ∈ ext,
      shapePoint (⟨y.val.1,ordered y.val.1 hy⟩ : ProtectedExterior) key.first key.second y.val.2 ∈ row.occupied)
    (hρ : 0 < D.ρ) (rows : RowKernelStatement) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (weight : Measurable (responseWeight D))
    (hPrefix : key.freshPart = .prefix) (band : Fin key.rankCount → ℕ)
    (onBand : ∀ j y, y ∈ S → freeQuantile D (y.2 j) ∈ cdfBand D (band j))
    (slot : Fin key.rankCount)
    (name : let T := nativeTemplateSummandV1 row
      (reservedPayingSlotNamesV5 key)[slot.val]? =
        nativeClassOriginNameV1 (T.history.testedOrigin (if key.originalFirst then T.second else T.first))) :
    let A := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
    (∀ y ∈ S, ∀ M : Marked.SourceMoves D 4, A.moves key y = some M → let T := M.reservedSummand
      key.meet M = pairMeet T.history.original (if key.originalFirst then T.second else T.first)) →
    RankVariationBound (selectedStratumRankCoefficientV1 A key slot S) V →
    ∃ R : {P : ReservedCoverPieceV2 D (orderedTest X) a A false i J C V // P.key = key},
      (R.property ▸ R.val.term.native.occupied : Set key.Labels) = S ∧ R.val.route = .onStem := by
  intro A geometry variation
  obtain ⟨P,hSet,hName⟩ := selectedPieceOnSaved_of_nativeStratumV1 (a := a) test saved ordered choices g key
    row hKey hS hNonempty occupied native nativeProtectedSides nativeProtectedSides_named hρ rows scalar variance weight false
  have hSlot : P.native.slot = slot := slot_from_name_unique key (hName.trans name.symm)
  have hVariation : RankVariationBound (selectedPrefixCoefficientV1 P) V := by
    rw [pieceRankCoefficient_eq_stratum P, hSet]
    rw [hSlot]
    exact variation
  let piece := reservedSelectedOnStemPieceV1 (J := J) domain test saved hC P hPrefix
    (fun y hy => geometry y (hSet ▸ hy) _ (P.moves_eq y hy)) band
    (fun j y hy => onBand j y (hSet ▸ hy)) hVariation
  exact ⟨⟨piece,rfl⟩,hSet,rfl⟩

end SKUpper.Route
