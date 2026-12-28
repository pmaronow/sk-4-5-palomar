module
public import SKUpper.Assemblies.VI.ReservedSelectedRawThermalStratumV1
public import SKUpper.Assemblies.VI.ReservedSelectedNativeMeetBorelV1
import all SKUpper.Definitions.Local.VI.ReservedThermalV3
public import SKUpper.Assemblies.VI.ReservedNativeTrivialReceiversV5
import all SKUpper.Assemblies.VI.ReservedSelectedRawJointStratumV1
import all SKUpper.Assemblies.VI.ReservedNativeTrivialReceiversV5

public section
noncomputable section
open MeasureTheory Set FourPapersCommon

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule
set_option maxHeartbeats 1800000

theorem selectedElapsedThermalPiece_of_nativeStratumV1
    {D : Trial} {K : Constants D.β}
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
    (thermal : key.freshPart = .thermal)
    (band : Fin key.rankCount → ℕ) (onBand : ∀ j y, y ∈ S → freeQuantile D (y.2 j) ∈ cdfBand D (band j)) :
    let A := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
    (∀ y ∈ S, ∀ M : Marked.SourceMoves D 4, A.moves key y = some M →
      let X := M.reservedSummand
      let f := pairMeet X.history.original (if key.originalFirst then X.second else X.first)
      y.1.2 ≤ f ∧ reservedOriginalMeetV2 key M ≤ f) →
    ∃ R : {P : ReservedCoverPieceV2 D (orderedTest X) a A false i J C V // P.key = key},
      (R.property ▸ R.val.term.native.occupied : Set key.Labels) = S ∧ R.val.route = .unusedThermal := by
  intro A elapsed
  obtain ⟨P,hSet,_⟩ := selectedPieceOnSaved_of_nativeStratumV1 (a := a) test saved
    ordered choices g key row hKey hS hNonempty occupied native nativeProtectedSides
    nativeProtectedSides_named hρ rows scalar variance weight false
  let Q : ReservedPairedNativePieceV3 D (orderedTest X) a false A key :=
    { P with
      retainedSides := fun _ => []
      retainedSidesNamed := by intro y hy; simp }
  have dep (y : Q.native.occupied) : Q.thermalDeparture y false := by
    have hy : y.val ∈ S := hSet ▸ y.property
    have h := elapsed y.val hy (P.native.source y.val) (P.moves_eq y.val y.property)
    unfold ReservedPairedNativePieceV3.thermalDeparture
    dsimp only
    refine ⟨fun impossible => (Bool.false_ne_true impossible).elim,?_,?_⟩
    · intro i
      exact Fin.elim0 i
    · intro j hj
      left
      rw [Q.marks y.val y.property]
      rcases hj with rfl | ho
      · have hQ := (reservedPairedPiece_namedThermalLevelsV4 Q y.property).2.1
        exact hQ.trans_le h.1
      · subst j
        have hOriginal : reservedSourceMark (Q.native.source y.val)
            (if key.originalFirst then 1 else 2) =
            reservedOriginalMeetV2 key (Q.native.source y.val) := by
          cases b : key.originalFirst <;> simp [b, reservedSourceMark, reservedOriginalMeetV2]
        rw [hOriginal]
        exact h.2
  let piece := reservedNativeThermalPieceV5 (V := V) (J := J) test saved hC false
    Q thermal band (fun j y hy => onBand j y (hSet ▸ hy)) (fun _ y => ⟨false,dep y⟩)
  exact ⟨⟨piece,rfl⟩,hSet,rfl⟩

end SKUpper.Route
