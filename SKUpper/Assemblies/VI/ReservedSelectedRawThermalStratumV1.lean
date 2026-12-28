module
public import SKUpper.Assemblies.VI.ReservedSelectedRawJointStratumV1
public import SKUpper.Assemblies.VI.ReservedNativeTrivialReceiversV5
import all SKUpper.Assemblies.VI.ReservedSelectedRawJointStratumV1
import all SKUpper.Assemblies.VI.ReservedNativeTrivialReceiversV5

public section
noncomputable section
open MeasureTheory Set

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule
set_option maxHeartbeats 1800000

theorem selectedRawThermalPiece_of_nativeStratumV1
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
    ∃ R : {P : ReservedCoverPieceV2 D (orderedTest X) a A true i J C V // P.key = key},
      (R.property ▸ R.val.term.native.occupied : Set key.Labels) = S ∧ R.val.route = .jointThermal := by
  obtain ⟨P,hSet,_⟩ := selectedPieceOnSaved_of_nativeStratumV1 (a := a) test saved
    ordered choices g key row hKey hS hNonempty occupied native nativeProtectedSides
    nativeProtectedSides_named hρ rows scalar variance weight true
  let piece := reservedNativeThermalPieceV5 (V := V) (J := J) test saved hC true
    P thermal band (fun j y hy => onBand j y (hSet ▸ hy)) (by intro impossible; cases impossible)
  exact ⟨⟨piece,rfl⟩,hSet,rfl⟩

end SKUpper.Route
