module
public import SKUpper.Marked.NativeScheduledRows
public import SKUpper.Marked.NativeHistorySchedule

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory FourPapersCommon
open scoped Classical

namespace SKUpper.Marked.NativeSchedule.RowIndex

open SKUpper.Route (MoveSlot ScheduledRowCell)

set_option backward.isDefEq.respectTransparency false

theorem transferSlot_append_heq {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H}
    (e : A = B) {D : Trial} {S : AddressedSource D A.after} {T : AddressedSource D B.after}
    (h : HEq S T) (s : MoveSlot B.after.vertices B.arity) (v : ℝ × ℝ) :
    HEq (((transferSlot e s).sample v).apply S) ((s.sample v).apply T) := by
  cases e
  cases h
  rfl

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)

theorem row_firstAppend_flatten (g : AllGeometry choices) (p : J.secondFiber)
    (h : J.left.canonical p.val.1.val.2 = p.val.1.val.2) :
    (J.row g).firstAppend p.val.1.val.1 p.val.1.val.2 = J.firstCell.append p.val.1 :=
  J.firstAppend_eq g p.val.1 h

theorem row_secondAppend_flatten (g : AllGeometry choices) (p : J.secondFiber)
    (h₁ : J.left.canonical p.val.1.val.2 = p.val.1.val.2)
    (h₂ : J.right.canonical p.val.2 = p.val.2) :
    HEq ((J.row g).secondAppend p.val.1.val.1 p.val.1.val.2 p.val.2) (J.secondCell.append p) := by
  have head := J.firstAppend_eq g p.val.1 h₁
  have h : J.firstGuard p.val.1.val := ⟨p.val.1.property, h₁⟩
  have hx := pipeline_sample_second choices g J.first p.val.1 h₁
  change HEq (((J.secondSlot g p.val.1.val.1 p.val.1.val.2).sample p.val.2).apply
    ((pipeline choices g F).second p.val.1.val.1 (J.left.sample p.val.1.val.2))) _
  rw [secondSlot, dite_eq_left h]
  exact (transferSlot_append_heq head hx J.right p.val.2).trans
    (heq_of_eq (sourceAt_sample choices J.second p h₂))

def recordKernel {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    Kernel J.occupied (RawSample m J.secondCell.template.after.original.tree) :=
  (J.secondCell.output.recordKernel R hR).comap J.lift J.measurable_lift

theorem append_recordLaw_heq {m k : ℕ} (R : CascadeRow m) {H : HistoryTree k}
    {A B : AddressedAppend H} (e : A = B) {U : AddressedAppend A.after} {V : AddressedAppend B.after}
    (h : HEq U V) :
    HEq (rawLaw R U.after.original.level U.after.original.tree)
      (rawLaw R V.after.original.level V.after.original.tree) := by
  cases e
  cases h
  rfl

theorem recordKernel_eq_rawLaw {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : AllGeometry choices) (z : J.occupied) :
    HEq (J.recordKernel R hR z) ((J.row g).recordLaw R z.val.1.1 z.val.1.2 z.val.2) := by
  let p := J.lift z
  have hs : p ∈ J.support := J.lift_support z
  have head := J.row_firstAppend_flatten g p hs.1
  have last := J.row_secondAppend_flatten g p hs.1 hs.2.1
  have he := (append_recordLaw_heq R head last).symm
  change HEq (J.secondCell.output.recordKernel R hR p) _
  rw [HistoryFamily.recordKernel_apply, ← J.flatten_lift z]
  exact he

end SKUpper.Marked.NativeSchedule.RowIndex
