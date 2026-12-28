module
public import SKUpper.Route.Marked.RestEndpointKernel
public import SKUpper.Route.ScheduledSignedOuterSections
import all SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace SKUpper.Route.RestEndpoint

open Marked.NativeSchedule (AllGeometry HistoryFamily RowIndex pipeline)
open ThermalPhaseSchedule (Exterior connected)
open private joinSummand from SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
set_option backward.isDefEq.respectTransparency false

def rowPayoff (D : Trial) (q : Level) {H : HistoryTree 4} (X : ConnectedSummand H) : ℝ :=
  scalarSourceCumulant D X 0 1 * restCovarianceAt X.history
    (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3))) (appendRestMoment X false) 1

def readout {D : Trial} (q : Level) (F : ScheduledAppends D Exterior 4) : ScheduledMoveRows.Readout F :=
  fun x => pairedRestPayoffV6 q (connected F x)

private theorem sameRead {D : Trial} {H : HistoryTree 4} (q : Level)
    {A A' : AddressedAppend H} {B : AddressedAppend A.after} {B' : AddressedAppend A'.after}
    (h₁ : A = A') (h₂ : HEq B B') :
    rowPayoff D q (joinSummand A B) = rowPayoff D q (joinSummand A' B') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

theorem measurable_unweightedRest_atLevel {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D} (g : AllGeometry choices)
    {F : Marked.NativeSchedule.HistoryFamily Exterior 4} (J : Marked.NativeSchedule.RowIndex choices F) (q : Exterior → Level) (hq : Measurable q) :
    Measurable (J.unweightedPayoff g (fun x => readout (q x) (Marked.NativeSchedule.pipeline choices g F) x)) := by
  let f (p : J.secondFiber) := rowPayoff D (q p.val.1.val.1) (joinSummand (J.firstCell.append p.val.1) (J.secondCell.append p))
  have sr := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 dom.2.2
  have hx : Measurable (fun p : J.secondFiber => p.val.1.val.1) :=
    measurable_subtype_coe.fst.comp measurable_subtype_coe.fst
  have hm : Measurable f := measurable_restPayoff_atLevel J dom sr.admissible sr.monotone.measurable
    (fun p => q p.val.1.val.1) (hq.comp hx)
  convert J.measurable_canonicalRead f hm using 1
  funext z
  by_cases hz : z ∈ J.canonicalDomain
  · let p := J.canonicalLift ⟨z,hz⟩
    have hp := J.canonicalLift_mem ⟨z,hz⟩
    have he : J.flatten p = z := J.flatten_canonicalLift ⟨z,hz⟩
    rw [Marked.NativeSchedule.RowIndex.unweightedPayoff, Set.indicator_of_mem hz, dite_eq_left hz]
    change _ = f p
    rw [← he]
    exact sameRead (q p.val.1.val.1) (J.row_firstAppend_flatten g p hp.1) (J.row_secondAppend_flatten g p hp.1 hp.2)
  · simp [Marked.NativeSchedule.RowIndex.unweightedPayoff,hz]

theorem measurable_unweightedRest {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D} (g : AllGeometry choices)
    {F : Marked.NativeSchedule.HistoryFamily Exterior 4} (J : Marked.NativeSchedule.RowIndex choices F) (q : Level) :
    Measurable (J.unweightedPayoff g (readout q (Marked.NativeSchedule.pipeline choices g F))) :=
  measurable_unweightedRest_atLevel dom g J (fun _ => q) measurable_const

theorem fixedFirstSections {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D} (g : AllGeometry choices)
    (F : Marked.NativeSchedule.HistoryFamily Exterior 4) (q : Level) :
    ScheduledSignedFixedFirstSections g F (readout q (Marked.NativeSchedule.pipeline choices g F)) :=
  scheduledSignedFixedFirstSections_of_rawRows g F _ (fun J => measurable_unweightedRest dom g J q)

theorem fixedFirstIntegrable {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D} (g : AllGeometry choices)
    (F : Marked.NativeSchedule.HistoryFamily Exterior 4) (q : Level) (x : Exterior)
    (u : (connected (Marked.NativeSchedule.pipeline choices g F) x).FirstChoice) :
    let A := connected (Marked.NativeSchedule.pipeline choices g F) x
    ProtectedReuseChoiceV2.WithinMoveIntegrable (D:=D) (u.apply A.first).after (pairedRestPayoffV6 q A u) := by
  have sr := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 dom.2.2
  exact scheduledSignedInnerIntegrable_of_rankSections g F (readout q (Marked.NativeSchedule.pipeline choices g F)) (fixedFirstSections dom g F q)
    (M:=96 * endpointWidth D.N) (by unfold endpointWidth; positivity)
    (fun y b c => pairedRestPayoff_abs_le dom sr q (connected (Marked.NativeSchedule.pipeline choices g F) y) b c) x u

theorem restAppendIntegrable {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D} (g : AllGeometry choices)
    (F : Marked.NativeSchedule.HistoryFamily Exterior 4) (q : Level) (x : Exterior) :
    let A := connected (Marked.NativeSchedule.pipeline choices g F) x
    ProtectedReuseChoiceV2.AppendIntegrable A (pairedRestPayoffV6 q A) := by
  have sr := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 dom.2.2
  exact scheduledSignedAppendIntegrable_of_rawRows g F (readout q (Marked.NativeSchedule.pipeline choices g F))
    (fun J => measurable_unweightedRest dom g J q) (M:=96 * endpointWidth D.N)
    (by unfold endpointWidth; positivity) (fun y b c => pairedRestPayoff_abs_le dom sr q (connected (Marked.NativeSchedule.pipeline choices g F) y) b c) x

theorem protectedRestAppendIntegrable {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D} (g : AllGeometry choices)
    (strict : Bool) (z : Exterior) :
    let pair := ThermalPhaseSchedule.selection choices g z.val.1 z.val.2 z.property.1 z.property.2.1 z.property.2.2
    let A := (pair.originalAppendV6 strict).val
    ProtectedReuseChoiceV2.AppendIntegrable A (pairedRestPayoffV6 z.val.2 A) := by
  dsimp only
  rw [ThermalPhaseSchedule.selection_appends choices g strict z]
  exact restAppendIntegrable dom g (ThermalPhaseSchedule.phaseFamily strict) z.val.2 z

theorem measurable_originalEarlier_rest {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D} (g : AllGeometry choices)
    (strict : Bool) (J : Marked.NativeSchedule.RowIndex choices (ThermalPhaseSchedule.phaseFamily strict)) :
    Measurable (J.unweightedPayoff g (fun z => readout z.val.2 (ThermalPhaseSchedule.phaseAppends choices g strict) z)) :=
  measurable_unweightedRest_atLevel dom g J _ measurable_subtype_coe.snd

end SKUpper.Route.RestEndpoint
