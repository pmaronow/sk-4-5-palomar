module
public import SKUpper.Assemblies.VI.ReservedSelectedNativeCoefficientBorelV1
public import SKUpper.Assemblies.VI.ReservedSelectedNativeChartBorelV1
public import SKUpper.Assemblies.VI.ReservedSelectedReadLawV1
import all SKUpper.Assemblies.VI.ReservedSelectedNativeCoefficientBorelV1

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule
set_option maxHeartbeats 3200000

theorem selectedReadRow_of_nativeStratumV1 {D : Trial} {ext : Set (Level × Level)}
    (ordered : ∀ z ∈ ext, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : AllGeometry choices) (key : ReservedSourceKeyV2)
    (J : RowIndex choices (protectedScheduledFamilyV1 key.tied))
    (hKey : J.shapeKey = (key.first,key.second))
    {S : Set key.Labels} (hS : MeasurableSet S) (hNonempty : S.Nonempty)
    (occupied : S ⊆ (ReservedPairedAppendsV3.ofSelection
      (protectedReuseSelectionOfScheduledV1 choices g) ordered).occupied key)
    (native : ∀ y : S, ∃ hy : y.val.1 ∈ ext,
      shapePoint (⟨y.val.1,ordered y.val.1 hy⟩ : ProtectedExterior) key.first key.second y.val.2 ∈ J.occupied)
    (slot : Fin key.rankCount) (name : Option ℕ)
    (named : (reservedPayingSlotNamesV5 key)[slot.val]? = name)
    (hName : let T := nativeTemplateSummandV1 J
      nativeClassOriginNameV1 (T.history.testedOrigin (if key.originalFirst then T.second else T.first)) = name)
    (sides : (M : Marked.SourceMoves D 4) → List (Fin M.second.arity))
    (hSides : ∀ M : Marked.SourceMoves D 4, let X := M.reservedSummand
      (sides M).Nodup ∧ ∀ j ∈ sides M, j ≠ X.original 0 ∧
        j ∈ List.ofFn X.original ++ [X.first.1,X.first.2,X.second.1,X.second.2])
    (hρ : 0 < D.ρ) (rows : RowKernelStatement) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (weight : Measurable (responseWeight D)) :
    let A := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
    ∃ R : ReservedPairedSelectedRowV1 A key,
      R.occupied = S ∧ R.slot = slot ∧ Measurable R.coefficient ∧ ∀ a raw, Measurable (R.readLaw a raw) := by
  let A := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
  let extOf (y : S) : ProtectedExterior := ⟨y.val.1,ordered y.val.1 (native y).choose⟩
  let pt (y : S) := shapePoint (extOf y) key.first key.second y.val.2
  let chart (y : S) : J.occupied := ⟨pt y,(native y).choose_spec⟩
  let source (y : S) := scheduledRowMovesV1 (J.row g) (pt y)
  let T := nativeTemplateSummandV1 J
  let G := T.history.original
  have hPoint : Measurable pt := (measurable_nativeShapePointV1 key.first key.second).comp
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk.prodMk (measurable_snd.comp measurable_subtype_coe))
  have hChart : Measurable chart := hPoint.subtype_mk
  have hMoves (y : S) : A.moves key y.val = some (source y) :=
    selectedKeyMoves_eq_nativeRowV1 ordered choices g key y.val (native y).choose J hKey (native y).choose_spec
  have hRanks (y : S) : (source y).ranks = List.ofFn y.val.2 := by
    obtain ⟨M,hM,hr,_,_⟩ := reservedOccupied_payingSlotV5 A (occupied y.property)
    have same : M = source y := Option.some.inj (hM.symm.trans (hMoves y))
    exact same ▸ hr
  have hPays (y : S) : key.paysAt D y.val (source y) slot := by
    apply (reservedOccupied_paysAt_iff_nameV5 A (occupied y.property) (hMoves y) slot).mpr
    exact named.trans (((classSevenNativeMask_and_name_eq_templateV1 J g (chart y) key).2).trans hName).symm
  have hShape (y : S) := J.fixedNativeHistory_on_occupiedV1 g (chart y)
  choose width history original first second using hShape
  let path := reservedClassSchedulePathV6 T.original T.first T.second
  have hPath (y : S) : Fin.cast (width y).symm ∘ path = reservedSourcePath (source y) := by
    funext j
    apply Fin.ext
    fin_cases j
    · change (T.original 2).val = ((source y).reservedSummand.original 2).val
      exact (congrArg Fin.val (congrFun (original y) 2)).symm
    · change T.first.1.val = (source y).reservedSummand.first.1.val
      exact (congrArg (fun pair => pair.1.val) (first y)).symm
    · change T.second.1.val = (source y).reservedSummand.second.1.val
      exact (congrArg (fun pair => pair.1.val) (second y)).symm
  let R : ReservedPairedSelectedRowV1 A key := {
    occupied := S
    occupiedMeasurable := hS
    inhabitant := hNonempty
    occupiedSubset := occupied
    moves := source
    movesEq := hMoves
    ranks := hRanks
    slot := slot
    paysAt := hPays
    arity := T.arity
    arityEq := fun y => (width y).symm
    path := path
    pathEq := hPath
    sides := fun y => sides (source y)
    sidesNamed := fun y => hSides (source y) }
  have hWeight : Measurable (responseWeight D ∘ (Subtype.val : ProtectedExterior → _)) :=
    weight.comp measurable_subtype_coe
  let coeff (z : J.occupied) : ℝ :=
    let M := scheduledRowMovesV1 (J.row g) z.val
    key.outside D z.val.1.1.val M * M.coefficient
  have hCoeff : Measurable coeff :=
    measurable_nativeRowSignedCoefficientV1 J g key (Subtype.val : ProtectedExterior → Level × Level)
      hWeight scalar variance
  have hEq : R.coefficient = coeff ∘ chart := by funext y; rfl
  have hCoefficient : Measurable R.coefficient := hEq.symm ▸ hCoeff.comp hChart
  let schedule (y : S) := J.fixedNativeClockV1 (chart y)
  have measured (j : ℕ) : Measurable (fun y => schedule y j) := (J.measurable_fixedNativeClockV1 j).comp hChart
  have valid (y : S) : Antitone (schedule y) ∧ schedule y 0 = 1 ∧ schedule y G.depth = 0 :=
    (J.secondCell.output.history (J.lift (chart y))).original.schedule
  refine ⟨R,rfl,rfl,hCoefficient,fun a raw => ?_⟩
  apply measurable_selectedReadLawV1 hρ rows R G.tree G.labels schedule measured valid T.original T.first T.second ?_ a raw
  intro y
  refine ⟨?_,original y,first y,second y⟩
  exact (original_cast_eq (width y) (source y).reservedSummand.history).symm.trans
    (congrArg HistoryTree.original (history y))

end SKUpper.Route
