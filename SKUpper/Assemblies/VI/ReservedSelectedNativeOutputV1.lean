module
public import SKUpper.Marked.NativeScheduledRowKernels

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace SKUpper.Marked.NativeSchedule.RowIndex

private theorem twoAppendReadout_of_heq {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H}
    (h : A = B) {U : AddressedAppend A.after} {V : AddressedAppend B.after} (e : HEq U V) :
    ∃ d : U.arity = V.arity,
      cast (congrArg OriginalTree d) U.after.original = V.after.original ∧
      Fin.cast d ∘ U.keep.spin ∘ A.keep.spin = V.keep.spin ∘ B.keep.spin ∧
      (Fin.cast d (U.keep.spin A.first), Fin.cast d (U.keep.spin A.second)) =
        (V.keep.spin B.first, V.keep.spin B.second) ∧
      (Fin.cast d U.first, Fin.cast d U.second) = (V.first, V.second) := by
  cases h
  cases e
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)

theorem fixedNativeOutput_of_supportV1 (g : AllGeometry choices)
    (p : J.secondFiber) (h : p ∈ J.support) :
    let x := p.val.1.val.1
    let w := p.val.1.val.2
    let v := p.val.2
    let C := J.row g
    ∃ d : (C.secondAppend x w v).arity = J.secondCell.template.arity,
      cast (congrArg OriginalTree d) (C.secondAppend x w v).after.original =
        (J.secondCell.output.history p).original ∧
      Fin.cast d ∘ C.oldInFinal x w v =
        J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin ∧
      (Fin.cast d (C.firstInFinal x w v).1, Fin.cast d (C.firstInFinal x w v).2) =
        (J.secondCell.template.keep.spin J.firstCell.template.first,
          J.secondCell.template.keep.spin J.firstCell.template.second) ∧
      (Fin.cast d (C.secondInFinal x w v).1, Fin.cast d (C.secondInFinal x w v).2) =
        (J.secondCell.template.first, J.secondCell.template.second) := by
  exact twoAppendReadout_of_heq (J.row_firstAppend_flatten g p h.1)
    (J.row_secondAppend_flatten g p h.1 h.2.1)

def fixedNativeClockV1 (z : J.occupied) (n : ℕ) : Level :=
  (J.secondCell.output.history (J.lift z)).original.level n

theorem measurable_fixedNativeClockV1 (n : ℕ) :
    Measurable (fun z : J.occupied => J.fixedNativeClockV1 z n) :=
  (J.secondCell.output.measurable_relevel (J.secondCell.template.after.original.level n)).comp J.measurable_lift

end SKUpper.Marked.NativeSchedule.RowIndex
