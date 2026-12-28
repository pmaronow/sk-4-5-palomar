module
public import SKUpper.Assemblies.VI.ReservedSelectedNativeClassMaskV1
import all SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6

public section
noncomputable section
open MeasureTheory Set

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule

private theorem original_cast_eq {k l : ℕ} (e : k = l) (H : HistoryTree k) :
    (cast (congrArg HistoryTree e) H).original = cast (congrArg OriginalTree e) H.original := by
  cases e
  rfl

theorem measurable_nativeRowScalarCumulantV1 {I : Type} [MeasurableSpace I] {D : Trial}
    {choices : SourceChoices D} {F : HistoryFamily I 4} (J : RowIndex choices F)
    (g : AllGeometry choices) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) :
    Measurable (fun z : J.occupied => scalarSourceCumulant D
      (scheduledRowMovesV1 (J.row g) z.val).reservedSummand 0 1) := by
  let Y := nativeTemplateSummandV1 J
  let G := Y.history.original
  have hm := measurable_reservedScalarCumulantOnScheduleV5 D scalar variance G.tree
    J.fixedNativeClockV1 J.measurable_fixedNativeClockV1
    (fun j => let ab := classScheduleScalarPairsV6 Y.original Y.first Y.second j
      (G.labels ab.1,G.labels ab.2))
  convert hm using 1
  funext z
  let X := (scheduledRowMovesV1 (J.row g) z.val).reservedSummand
  let H := J.secondCell.output.history (J.lift z)
  obtain ⟨e,hH,hO,hF,hS⟩ := J.fixedNativeHistory_on_occupiedV1 g z
  have hG : cast (congrArg OriginalTree e) X.history.original = H.original :=
    (original_cast_eq e X.history).symm.trans (congrArg HistoryTree.original hH)
  exact classScheduleScalar_eq_actualV6 X H.original Y.original Y.first Y.second e hG (congrFun hO) hF hS

theorem measurable_nativeRowSignedCoefficientV1 {I : Type} [MeasurableSpace I] {D : Trial}
    {choices : SourceChoices D} {F : HistoryFamily I 4} (J : RowIndex choices F)
    (g : AllGeometry choices) (key : ReservedSourceKeyV2)
    (exterior : I → Level × Level) (weight : Measurable (responseWeight D ∘ exterior))
    (scalar : AdmissibleRow (responseScalarRow D)) (variance : Measurable (varianceMap D)) :
    Measurable (fun z : J.occupied =>
      let M := scheduledRowMovesV1 (J.row g) z.val
      key.outside D (exterior z.val.1.1) M * M.coefficient) := by
  have hCoef (z : J.occupied) : (scheduledRowMovesV1 (J.row g) z.val).coefficient =
      J.coefficient (J.lift z) := by
    change (J.row g).coefficient z.val = _
    rw [← J.flatten_lift z]
    exact J.row_coefficient_flatten g (J.lift z) (J.lift_support z).1
  have hMove : Measurable (fun z : J.occupied => (scheduledRowMovesV1 (J.row g) z.val).coefficient) := by
    simp_rw [hCoef]
    exact J.measurable_coefficient.comp J.measurable_lift
  have hScalar := measurable_nativeRowScalarCumulantV1 J g scalar variance
  have hExt : Measurable (fun z : J.occupied => z.val.1.1) :=
    (measurable_fst.fst : Measurable (fun x : (I × (ℝ × ℝ)) × (ℝ × ℝ) => x.1.1)).comp measurable_subtype_coe
  have hWeight := weight.comp hExt
  exact ((((measurable_const (a := if key.tied then (1 : ℝ) else -1)).mul hWeight).mul_const
    (sourcePrefactor D true)).mul hScalar).mul hMove

end SKUpper.Route
