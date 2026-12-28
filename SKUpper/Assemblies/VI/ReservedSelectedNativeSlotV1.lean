module
public import SKUpper.Assemblies.VI.ReservedSelectedNativeClassMaskV1

public section
noncomputable section
open MeasureTheory Set

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule

theorem selectedNativeSlot_of_occupiedV1 {D : Trial} {ext : Set (Level × Level)}
    (ordered : ∀ z ∈ ext, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : AllGeometry choices) (key : ReservedSourceKeyV2)
    (J : RowIndex choices (protectedScheduledFamilyV1 key.tied)) (hKey : J.shapeKey = (key.first,key.second))
    (y : key.Labels) (hy : y.1 ∈ ext)
    (hOcc : y ∈ (ReservedPairedAppendsV3.ofSelection
      (protectedReuseSelectionOfScheduledV1 choices g) ordered).occupied key)
    (hRow : shapePoint (⟨y.1,ordered y.1 hy⟩ : ProtectedExterior) key.first key.second y.2 ∈ J.occupied) :
    let T := nativeTemplateSummandV1 J
    ∃ slot : Fin key.rankCount, (reservedPayingSlotNamesV5 key)[slot.val]? =
      nativeClassOriginNameV1 (T.history.testedOrigin (if key.originalFirst then T.second else T.first)) := by
  let A := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
  let z : J.occupied := ⟨_,hRow⟩
  let N := scheduledRowMovesV1 (J.row g) z.val
  have hN := selectedKeyMoves_eq_nativeRowV1 ordered choices g key y hy J hKey hRow
  obtain ⟨M,hM,_,slot,hp⟩ := reservedOccupied_payingSlotV5 A hOcc
  have same : M = N := Option.some.inj (hM.symm.trans hN)
  have hpN : key.paysAt D y N slot := by rw [← same]; exact hp
  have hName := (reservedOccupied_paysAt_iff_nameV5 A hOcc hN slot).mp hpN
  exact ⟨slot,hName.trans (classSevenNativeMask_and_name_eq_templateV1 J g z key).2⟩

end SKUpper.Route
