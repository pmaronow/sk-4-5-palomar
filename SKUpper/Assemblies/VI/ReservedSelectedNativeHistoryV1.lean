module
public import SKUpper.Assemblies.VI.ReservedSelectedNativeKeyRowsV1
public import SKUpper.Assemblies.VI.ReservedPayingSlotAssignmentV5
import all SKUpper.Marked.NativeMoveSchedule

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace SKUpper.Marked.NativeSchedule.RowIndex

private theorem twoAppendHistory_of_heq {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H}
    (h : A = B) {U : AddressedAppend A.after} {V : AddressedAppend B.after} (e : HEq U V) :
    ∃ d : U.arity = V.arity,
      cast (congrArg HistoryTree d) U.after = V.after ∧
      Fin.cast d ∘ U.keep.spin ∘ A.keep.spin = V.keep.spin ∘ B.keep.spin ∧
      (Fin.cast d (U.keep.spin A.first), Fin.cast d (U.keep.spin A.second)) =
        (V.keep.spin B.first, V.keep.spin B.second) ∧
      (Fin.cast d U.first, Fin.cast d U.second) = (V.first, V.second) := by
  cases h
  cases e
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)

theorem fixedNativeHistory_of_supportV1 (g : AllGeometry choices)
    (p : J.secondFiber) (h : p ∈ J.support) :
    let x := p.val.1.val.1
    let w := p.val.1.val.2
    let v := p.val.2
    let C := J.row g
    ∃ d : (C.secondAppend x w v).arity = J.secondCell.template.arity,
      cast (congrArg HistoryTree d) (C.secondAppend x w v).after =
        J.secondCell.output.history p ∧
      Fin.cast d ∘ C.oldInFinal x w v =
        J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin ∧
      (Fin.cast d (C.firstInFinal x w v).1, Fin.cast d (C.firstInFinal x w v).2) =
        (J.secondCell.template.keep.spin J.firstCell.template.first,
          J.secondCell.template.keep.spin J.firstCell.template.second) ∧
      (Fin.cast d (C.secondInFinal x w v).1, Fin.cast d (C.secondInFinal x w v).2) =
        (J.secondCell.template.first, J.secondCell.template.second) := by
  exact twoAppendHistory_of_heq (J.row_firstAppend_flatten g p h.1)
    (J.row_secondAppend_flatten g p h.1 h.2.1)

theorem fixedNativeHistory_on_occupiedV1 {F4 : HistoryFamily I 4} (J4 : RowIndex choices F4) (g : AllGeometry choices) (z : J4.occupied) :
    let M := Route.scheduledRowMovesV1 (J4.row g) z.val
    let X := M.reservedSummand
    ∃ d : X.arity = J4.secondCell.template.arity,
      cast (congrArg HistoryTree d) X.history = J4.secondCell.output.history (J4.lift z) ∧
      Fin.cast d ∘ X.original = J4.secondCell.template.keep.spin ∘ J4.firstCell.template.keep.spin ∧
      (Fin.cast d X.first.1, Fin.cast d X.first.2) =
        (J4.secondCell.template.keep.spin J4.firstCell.template.first,
          J4.secondCell.template.keep.spin J4.firstCell.template.second) ∧
      (Fin.cast d X.second.1, Fin.cast d X.second.2) =
        (J4.secondCell.template.first,J4.secondCell.template.second) := by
  let p := J4.lift z
  let Y := (Route.scheduledRowMovesV1 (J4.row g) (J4.flatten p)).reservedSummand
  have h : ∃ d : Y.arity = J4.secondCell.template.arity,
      cast (congrArg HistoryTree d) Y.history = J4.secondCell.output.history p ∧
      Fin.cast d ∘ Y.original = J4.secondCell.template.keep.spin ∘ J4.firstCell.template.keep.spin ∧
      (Fin.cast d Y.first.1, Fin.cast d Y.first.2) =
        (J4.secondCell.template.keep.spin J4.firstCell.template.first,
          J4.secondCell.template.keep.spin J4.firstCell.template.second) ∧
      (Fin.cast d Y.second.1, Fin.cast d Y.second.2) =
        (J4.secondCell.template.first,J4.secondCell.template.second) :=
    J4.fixedNativeHistory_of_supportV1 g p (J4.lift_support z)
  unfold Y at h
  rw [J4.flatten_lift z] at h
  exact h

end SKUpper.Marked.NativeSchedule.RowIndex
