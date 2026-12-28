module
public import SKUpper.Route.ObservedTwoSpines
public import SKUpper.Assemblies.VI.ReservedSelectedNativeKeyRowsV1
public import SKUpper.Native.PhysicalSummandForkEntrance

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper

namespace SKUpper.Route
open Marked

theorem reservedPaidPair_observedSpines {D : Trial} (key : ReservedSourceKeyV2)
    (M : Marked.SourceMoves D 4) :
    let R := physicalRow D
    let X := M.reservedSummand
    let G := X.history.original
    let f := if key.originalFirst then X.second else X.first
    let i := G.labels (X.original 0)
    let j := G.labels f.1
    (rawLaw R G.level G.tree).map (fun z =>
      ((z.1, fieldAlong R G.level G.tree i 0 z.2),
       (z.1, fieldAlong R G.level G.tree j 0 z.2))) =
      ((rowRoot R).bind (fun g => rowObservedPrefixKernel R 0 1 (g,0))) ⊗ₘ
        rowObservedPrefixKernel R (pairMeet G (X.original 0, f.1)) 1 := by
  dsimp only
  apply rawLaw_map_twoObservedSpines _ (physicalSourceRow_admissible D)
  · exact M.reservedSummand.history.original.schedule.2.1
  · exact M.reservedSummand.history.original.schedule.1
  · exact M.reservedSummand.history.original.schedule.2.2

theorem selectedOccupiedKey_twoObservedSpines {D : Trial} {exterior : Set (Level × Level)}
    (ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : Marked.NativeSchedule.AllGeometry choices)
    (key : ReservedSourceKeyV2) (y : key.Labels) (hy : y.1 ∈ exterior)
    (J : Marked.NativeSchedule.RowIndex choices (protectedScheduledFamilyV1 key.tied))
    (hKey : J.shapeKey = (key.first,key.second))
    (hPoint : Marked.NativeSchedule.shapePoint (⟨y.1,ordered y.1 hy⟩ : Marked.NativeSchedule.ProtectedExterior)
      key.first key.second y.2 ∈ J.occupied) :
    ∃ M : Marked.SourceMoves D 4,
      (ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered).moves key y =
        some M ∧
    let R := physicalRow D
    let X := M.reservedSummand
    let G := X.history.original
    let f := if key.originalFirst then X.second else X.first
    let i := G.labels (X.original 0)
    let j := G.labels f.1
    (rawLaw R G.level G.tree).map (fun z =>
      ((z.1, fieldAlong R G.level G.tree i 0 z.2),
       (z.1, fieldAlong R G.level G.tree j 0 z.2))) =
      ((rowRoot R).bind (fun g => rowObservedPrefixKernel R 0 1 (g,0))) ⊗ₘ
        rowObservedPrefixKernel R (pairMeet G (X.original 0, f.1)) 1 := by
  let z := Marked.NativeSchedule.shapePoint (⟨y.1,ordered y.1 hy⟩ : Marked.NativeSchedule.ProtectedExterior)
    key.first key.second y.2
  refine ⟨scheduledRowMovesV1 (J.row g) z, selectedKeyMoves_eq_nativeRowV1 ordered choices g key y hy J hKey hPoint, ?_⟩
  exact reservedPaidPair_observedSpines key _

end SKUpper.Route
