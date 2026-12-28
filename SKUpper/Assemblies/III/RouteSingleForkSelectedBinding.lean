module
public import SKUpper.Assemblies.III.SinglePrimitiveSelectedPrice
public import SKUpper.Marked.NativeScheduleSelection
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route
open Marked.NativeSchedule (AllGeometry SingleForkExterior)

open private BindingTest BindingTest.read BindingTest.value bindingTest_eq scalarRow_admissible
  from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main

def singleForkScheduledChoice {D : Trial} (choices : SourceChoices D) (geometry : AllGeometry choices)
    (q : SingleForkExterior) : singleForkAppendsChoice D q.val :=
  let F := Marked.NativeSchedule.singleForkAppends choices geometry
  ⟨⟨F.base q, F.first q, F.firstGeometry q, F.second q, F.secondGeometry q⟩,
    Marked.NativeSchedule.singleFork_original q, Marked.NativeSchedule.singleFork_named q,
    Marked.NativeSchedule.singleFork_nextMark q⟩

def singleForkScheduledBothFreshReadout {D : Trial} (choices : SourceChoices D)
    (geometry : AllGeometry choices) :
    ScheduledMoveRows.Readout (Marked.NativeSchedule.singleForkAppends choices geometry) :=
  fun q u v =>
    let X := (singleForkScheduledChoice choices geometry q).val.summand u v
    if singleForkDrawnV4 X then singleForkRawTestV4 (D := D) X else 0

theorem singleForkScheduledBothFresh_eq_realized {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (pruning : CompensatedSourcePrunedRecordLawStatement)
    (S : SingleForkRealizedSourceV4 D) (choices : SourceChoices D) (geometry : AllGeometry choices)
    (q : SingleForkExterior) : sourcePrefactor D false * ScheduledMoveRows.nativeValue
        (Marked.NativeSchedule.singleForkAppends choices geometry)
        (singleForkScheduledBothFreshReadout choices geometry) q = S.bothFresh q.val := by
  change BindingTest.value .fresh q.val (singleForkScheduledChoice choices geometry q).val =
    BindingTest.value .fresh q.val (Marked.singleForkRealizedAppendsV4 q.val S.choices S.realized).val
  exact bindingTest_eq clock (scalarRow_admissible D clock mass) pruning.2.1 pruning.2.2.2.1
    q.property _ _ .fresh

theorem singleForkSelectedBothFresh_eq_scheduledRows {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (pruning : CompensatedSourcePrunedRecordLawStatement)
    (B : SingleForkRestoredBindingV4 D)
    (rows : ScheduledMoveRows D (Marked.NativeSchedule.singleForkAppends
      (Marked.NativeSchedule.selectedChoices K tag domain) (Marked.NativeSchedule.selectedGeometry K tag domain)))
    (h : rows.Supports (singleForkScheduledBothFreshReadout
      (Marked.NativeSchedule.selectedChoices K tag domain) (Marked.NativeSchedule.selectedGeometry K tag domain)))
    (q : SingleForkExterior) :
    oneOriginalBothFreshQuadratic D q.val = sourcePrefactor D false * rows.evaluate
      (singleForkScheduledBothFreshReadout
        (Marked.NativeSchedule.selectedChoices K tag domain) (Marked.NativeSchedule.selectedGeometry K tag domain)) q := by
  rw [B.fresh q.property, ← h.expands q]
  exact (singleForkScheduledBothFresh_eq_realized clock mass pruning B.source _ _ q).symm

end SKUpper.Route
