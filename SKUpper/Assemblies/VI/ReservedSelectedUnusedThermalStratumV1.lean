module
public import SKUpper.Assemblies.VI.ReservedUnusedThermalFieldsV1
import all SKUpper.Assemblies.VI.ReservedNativeTrivialReceiversV5

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon

namespace SKUpper.Route

open Marked.NativeSchedule

private theorem selectedUnusedThermal_from_fields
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
    (∀ P : ReservedPairedNativePieceV3 D (orderedTest X) a false A key, P.native.occupied = S →
      ∀ y : P.native.occupied, ReservedUnusedThermalFields key (P.native.source y)) →
    ∃ R : {P : ReservedCoverPieceV2 D (orderedTest X) a A false i J C V // P.key = key},
      (R.property ▸ R.val.term.native.occupied : Set key.Labels) = S ∧
      (R.property ▸ R.val.bands : Fin key.rankCount → ℕ) = band ∧
      R.val.route = .unusedThermal ∧ ∀ y, R.val.term.retainedSides y = [] := by
  intro A receipt
  obtain ⟨P,hSet,_⟩ := selectedPieceOnSaved_of_nativeStratumV1 (a := a) test saved
    ordered choices g key row hKey hS hNonempty occupied native (fun _ => []) (by intro M; simp)
    hρ rows scalar variance weight false
  let Q : ReservedPairedNativePieceV3 D (orderedTest X) a false A key :=
    { P with retainedSides := fun _ => []
             retainedSidesNamed := by intro y hy; simp }
  have dep (y : Q.native.occupied) : Q.thermalDeparture y false :=
    thermalDeparture_of_unusedFields Q y rfl (receipt P hSet y)
  let piece := reservedNativeThermalPieceV5 (V := V) (J := J) test saved hC false Q thermal band
    (fun j y hy => onBand j y (hSet ▸ hy)) (fun _ y => ⟨false,dep y⟩)
  exact ⟨⟨piece,rfl⟩,hSet,rfl,rfl,fun _ => rfl⟩

theorem selectedUnusedThermalPiece_of_nativeStratum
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
      ReservedUnusedThermalFields key M) →
    ∃ R : {P : ReservedCoverPieceV2 D (orderedTest X) a A false i J C V // P.key = key},
      (R.property ▸ R.val.term.native.occupied : Set key.Labels) = S ∧
      (R.property ▸ R.val.bands : Fin key.rankCount → ℕ) = band ∧
      R.val.route = .unusedThermal ∧ ∀ y, R.val.term.retainedSides y = [] := by
  intro A fields
  apply selectedUnusedThermal_from_fields test saved hC ordered choices g key row hKey hS hNonempty occupied
    native hρ rows scalar variance weight thermal band onBand
  intro P hP y
  exact fields y.val (hP ▸ y.property) (P.native.source y) (P.moves_eq y.val y.property)

theorem selectedOffStemThermalPiece_of_nativeStratum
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
      key.meet M < pairMeet X.history.original (if key.originalFirst then X.second else X.first)) →
    ∃ R : {P : ReservedCoverPieceV2 D (orderedTest X) a A false i J C V // P.key = key},
      (R.property ▸ R.val.term.native.occupied : Set key.Labels) = S ∧
      (R.property ▸ R.val.bands : Fin key.rankCount → ℕ) = band ∧
      R.val.route = .unusedThermal ∧ ∀ y, R.val.term.retainedSides y = [] := by
  intro A contact
  apply selectedUnusedThermal_from_fields test saved hC ordered choices g key row hKey hS hNonempty occupied
    native hρ rows scalar variance weight thermal band onBand
  intro P hP y
  exact unusedThermalFields_of_offStem_contact P y
    (contact y.val (hP ▸ y.property) (P.native.source y) (P.moves_eq y.val y.property))

end SKUpper.Route
