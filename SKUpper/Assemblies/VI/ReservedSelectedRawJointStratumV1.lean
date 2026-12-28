module
public import SKUpper.Assemblies.VI.ReservedSelectedSavedPieceV1
public import SKUpper.Assemblies.VI.ReservedSelectedNativeSlotV1
public import SKUpper.Assemblies.VI.ReservedSelectedRawFixedJointPieceV1
import all SKUpper.Assemblies.VI.ReservedSelectedRawFixedJointPieceV1

public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule
set_option maxHeartbeats 2600000

private def nativeProtectedSides {D : Trial} (M : Marked.SourceMoves D 4) : List (Fin M.second.arity) :=
  let O := M.reservedSummand.original
  [O 1,O 2,O 3]

private theorem nativeProtectedSides_named {D : Trial} (M : Marked.SourceMoves D 4) :
    let X := M.reservedSummand
    (nativeProtectedSides M).Nodup ∧ ∀ j ∈ nativeProtectedSides M, j ≠ X.original 0 ∧
      j ∈ List.ofFn X.original ++ [X.first.1,X.first.2,X.second.1,X.second.2] := by
  let X := M.reservedSummand
  have hO : Function.Injective X.original := M.second.keep.spin_injective.comp M.first.keep.spin_injective
  change [X.original 1,X.original 2,X.original 3].Nodup ∧
    ∀ j ∈ [X.original 1,X.original 2,X.original 3], j ≠ X.original 0 ∧
      j ∈ List.ofFn X.original ++ [X.first.1,X.first.2,X.second.1,X.second.2]
  constructor
  · simp [hO.eq_iff]
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact ⟨fun h => by simpa using hO h, List.mem_append_left _ (List.mem_ofFn.mpr ⟨1,rfl⟩)⟩
    · exact ⟨fun h => by simpa using hO h, List.mem_append_left _ (List.mem_ofFn.mpr ⟨2,rfl⟩)⟩
    · exact ⟨fun h => by simpa using hO h, List.mem_append_left _ (List.mem_ofFn.mpr ⟨3,rfl⟩)⟩

theorem selectedRawJointPiece_of_nativeStratumV1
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
    (hPrefix : key.freshPart = .prefix) (later : Bool)
    (band : Fin key.rankCount → ℕ) (onBand : ∀ j y, y ∈ S → freeQuantile D (y.2 j) ∈ cdfBand D (band j))
    (geometry : ∀ y ∈ S, ∀ M : Marked.SourceMoves D 4,
      (ReservedPairedAppendsV3.ofSelection
        (protectedReuseSelectionOfScheduledV1 choices g) ordered).moves key y = some M →
      let T := M.reservedSummand
      key.meet M = pairMeet T.history.original (if key.originalFirst then T.second else T.first) ∧
      reservedOriginalMeetV2 key M = if later then y.1.1 else y.1.2) :
    let A := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
    ∃ R : {P : ReservedCoverPieceV2 D (orderedTest X) a A true i J C V // P.key = key},
      (R.property ▸ R.val.term.native.occupied : Set key.Labels) = S ∧ R.val.route = .fixedJoint := by
  obtain ⟨P,hSet,_⟩ := selectedPieceOnSaved_of_nativeStratumV1 (a := a) test saved
    ordered choices g key row hKey hS hNonempty occupied native nativeProtectedSides
    nativeProtectedSides_named hρ rows scalar variance weight true
  have hGeom (y) (hy : y ∈ P.native.occupied) := geometry y (hSet ▸ hy) _ (P.moves_eq y hy)
  let piece := reservedSelectedRawFixedJointPieceV1 (V := V) (J := J) domain test saved hC
    P hPrefix (fun y hy => (hGeom y hy).1) later (fun y hy => (hGeom y hy).2) band
    (fun j y hy => onBand j y (hSet ▸ hy))
  exact ⟨⟨piece,rfl⟩,hSet,rfl⟩

end SKUpper.Route
