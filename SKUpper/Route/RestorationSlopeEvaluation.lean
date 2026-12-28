module
public import SKUpper.Route.RestorationSlopeReadouts
public import SKUpper.Route.RestorationSlopeTransport

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped BigOperators Classical
namespace SKUpper.Route.RestorationSlope

open Marked.NativeSchedule

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem evaluate_measurable {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {I : Type} [MeasurableSpace I] {k : ℕ}
    {choices : SourceChoices D} (geometry : AllGeometry choices) {F : HistoryFamily I k}
    (Q : SplitTestOn D F) (positive : 0 < k) (color : Fin 2) (full : Bool) (t : ℝ) :
    Measurable (fun x => evaluate (Q.test x) (choices k (F.history x)) color full t) := by
  let b := ∫ w, splitIndependentFactorAt D color full t (freeQuantile D w) ∂freeRanks D.s
  have hW := connectedInsert_measurable choices Q dom positive color full t
  have hI := (Q.value_measurable dom t).mul_const b
  convert hW.add (hI.const_mul D.s) using 1
  funext x
  let X := Q.test x
  let A := choices k (F.history x)
  let B := sourceAt choices F x
  have he := withinInsert_eq_of_source dom X positive A B (geometry k (F.history x))
    (sourceAt_geometry choices geometry F x) color full t
  have hind := (splitIndependent_integrable_on_source dom A (geometry k (F.history x)) color full t).2
  change (withinMoveIntegral (D := D) X.history (fun w => (X.insert (w.apply A) color full).value t) +
      D.s * (X.value t * ∫ w, (splitIndependentRawTest D (A.independent w) color full).value t ∂freeRanks D.s)) =
    withinMoveIntegral (D := D) X.history (fun w => (X.insert (w.apply B) color full).value t) +
      D.s * (X.value t * b)
  rw [he,hind]

end SKUpper.Route.RestorationSlope
