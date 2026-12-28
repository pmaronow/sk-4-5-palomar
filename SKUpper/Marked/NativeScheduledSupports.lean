module
public import SKUpper.Route.Marked.NativeScheduleExpansion

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical BigOperators

namespace SKUpper.Marked.NativeSchedule

open SKUpper.Route (ScheduledMoveRows)

set_option backward.isDefEq.respectTransparency false

section
variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  (choices : SourceChoices D) (g : AllGeometry choices) (F : HistoryFamily I k)

private theorem scheduledCell_eq_row :
    let _ := Fintype.ofFinite (RowIndex choices F)
    let e := Fintype.equivFin (RowIndex choices F)
    ∀ J : RowIndex choices F, (scheduledRows choices g F).cell (e J) = J.row g := by
  dsimp only
  let _ := Fintype.ofFinite (RowIndex choices F)
  let e := Fintype.equivFin (RowIndex choices F)
  intro J
  change (e.symm (e J)).row g = J.row g
  rw [e.symm_apply_apply]

private theorem scheduledDensity_eq_payoff (f : ScheduledMoveRows.Readout (pipeline choices g F)) :
    let _ := Fintype.ofFinite (RowIndex choices F)
    let e := Fintype.equivFin (RowIndex choices F)
    ∀ J : RowIndex choices F, (scheduledRows choices g F).density f (e J) = J.payoff g f := by
  dsimp only
  let _ := Fintype.ofFinite (RowIndex choices F)
  let e := Fintype.equivFin (RowIndex choices F)
  intro J
  unfold ScheduledMoveRows.density
  dsimp only
  have hCell : (scheduledRows choices g F).cell (e J) = J.row g :=
    scheduledCell_eq_row choices g F J
  rw [hCell]
  rfl

theorem nativeValue_eq_scheduledEvaluate (f : ScheduledMoveRows.Readout (pipeline choices g F))
    (hm : ∀ j, Measurable ((scheduledRows choices g F).density f j))
    (hb : ∀ j, ∃ B : ℝ, ∀ y, |(scheduledRows choices g F).density f j y| ≤ B)
    (x : I) :
    ScheduledMoveRows.nativeValue (pipeline choices g F) f x =
      (scheduledRows choices g F).evaluate f x := by
  let _ := Fintype.ofFinite (RowIndex choices F)
  let e := Fintype.equivFin (RowIndex choices F)
  have hMeas (J : RowIndex choices F) : Measurable (J.payoff g f) :=
    scheduledDensity_eq_payoff choices g F f J ▸ hm (e J)
  have hBound (J : RowIndex choices F) : ∃ B, ∀ y, |J.payoff g f y| ≤ B :=
    scheduledDensity_eq_payoff choices g F f J ▸ hb (e J)
  rw [nativeValue_eq_sum_rows g F f hMeas hBound x]
  change (∑ J : RowIndex choices F, J.integral g f x) =
    ∑ j : Fin (Fintype.card (RowIndex choices F)), (e.symm j).integral g f x
  exact (e.symm.sum_comp (fun J : RowIndex choices F => J.integral g f x)).symm

theorem scheduledRows_supports_of_masked (f : ScheduledMoveRows.Readout (pipeline choices g F))
    (hm : ∀ j,
      let C := (scheduledRows choices g F).cell j
      Measurable (C.occupied.indicator (fun z =>
        f z.1.1 (C.firstMove z.1.1 z.1.2) (C.secondMove z.1.1 z.1.2 z.2))))
    (hb : ∀ j, ∃ B : ℝ, ∀ y, |(scheduledRows choices g F).density f j y| ≤ B) :
    (scheduledRows choices g F).Supports f := by
  let _ := Fintype.ofFinite (RowIndex choices F)
  let e := Fintype.equivFin (RowIndex choices F)
  apply supports_scheduledRows g F f
  · intro J
    have hCell : (scheduledRows choices g F).cell (e J) = J.row g :=
      scheduledCell_eq_row choices g F J
    exact hCell ▸ hm (e J)
  · intro J
    exact scheduledDensity_eq_payoff choices g F f J ▸ hb (e J)

end

end SKUpper.Marked.NativeSchedule
