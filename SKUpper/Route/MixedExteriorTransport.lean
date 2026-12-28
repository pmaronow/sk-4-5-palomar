module
public import SKUpper.Assemblies.III.RouteSingleForkSelectedBinding
public import SKUpper.Route.MixedRankPhysical
import all SKUpper.Route.MixedRankSections
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open Marked.NativeSchedule (AllGeometry SingleForkExterior)

open private forkBase_relabel forkIntegral_relabel ForkSummandRelabel
  ForkSummandRelabel.pair ForkSummandRelabel.pairMeet_eq ForkSummandRelabel.scalar_eq scalarRow_admissible
  from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
open private mixedRankValue mixedRankValue_abs_le from SKUpper.Route.MixedRankSections

def singleForkScheduledMixedReadout {D : Trial} (choices : SourceChoices D)
    (geometry : AllGeometry choices) (part : SingleForkMixedPartV4) :
    ScheduledMoveRows.Readout (Marked.NativeSchedule.singleForkAppends choices geometry) :=
  fun q => singleForkMixedPartTestV4 (singleForkScheduledChoice choices geometry q).val q.val part

def singleForkMixedSummandValue (D : Trial) (q : Level) (part : SingleForkMixedPartV4)
    {H : HistoryTree 2} (X : ConnectedSummand H) : ℝ :=
  if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X then 0
  else scalarSourceCumulant D X 0 1 * singleForkPartMomentV4 D X part

theorem singleForkMixedSummandValue_eq_readout {D : Trial} (A : ConnectedAppends D 2)
    (q : Level) (part : SingleForkMixedPartV4) (u : A.FirstChoice) (v : A.SecondChoice u) :
    singleForkMixedSummandValue D q part (A.summand u v) = singleForkMixedPartTestV4 A q part u v :=
  rfl

private theorem mixedSummandValue_eq_of_names {D : Trial} (clock : VarianceClockGeometry D)
    (scalar : AdmissibleRow (responseScalarRow D)) (marginal : OriginalMarginalStatement)
    (q : Level) (part : SingleForkMixedPartV4) {H J : HistoryTree 2}
    (X : ConnectedSummand H) (Y : ConnectedSummand J) (R : ForkSummandRelabel X Y) :
    singleForkMixedSummandValue D q part X = singleForkMixedSummandValue D q part Y := by
  have hpair : (fun i => Prod.map R.spin R.spin (X.pair 0 1 i)) = Y.pair 0 1 :=
    funext (fun i => R.pair i)
  have hMoment := mixedMomentOnTree_relabel D X.history.original Y.history.original R.spin
    (X.pair 0 1) R.meets part
  rw [hpair, mixedMomentOnTree_eq_summand, mixedMomentOnTree_eq_summand] at hMoment
  have hDrawn : singleForkDrawnV4 X = singleForkDrawnV4 Y := by
    simp only [singleForkDrawnV4, R.firstOrigin, R.secondOrigin]
  have hTagged : singleForkTaggedV4 q X ↔ singleForkTaggedV4 q Y := by
    simp only [singleForkTaggedV4, atOriginalTag, R.firstOrigin, R.secondOrigin,
      R.pairMeet_eq R.first, R.pairMeet_eq R.second]
  simp only [singleForkMixedSummandValue, hDrawn, hTagged, R.scalar_eq D clock scalar marginal, hMoment]

theorem singleForkScheduledMixed_eq_realized {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (S : SingleForkRealizedSourceV4 D)
    (choices : SourceChoices D) (geometry : AllGeometry choices) (part : SingleForkMixedPartV4)
    (q : SingleForkExterior) : sourcePrefactor D false * ScheduledMoveRows.nativeValue
      (Marked.NativeSchedule.singleForkAppends choices geometry)
      (singleForkScheduledMixedReadout choices geometry part) q = S.mixedPart part q.val := by
  let A := singleForkScheduledChoice choices geometry q
  let B := Marked.singleForkRealizedAppendsV4 q.val S.choices S.realized
  let law := Marked.compensatedSourcePrunedRecordV3
  have hterm := law.2.1
  obtain ⟨R,names,marks⟩ := forkBase_relabel hterm q.property.1 q.property.2 A B
  apply congrArg (sourcePrefactor D false * ·)
  exact forkIntegral_relabel A.val B.val hterm R names marks
    (A.property.2.2.trans B.property.2.2.symm) (singleForkMixedSummandValue D q.val part)
    (singleForkMixedSummandValue D q.val part)
    (fun X Y h => mixedSummandValue_eq_of_names clock (scalarRow_admissible D clock mass)
      law.2.2.2.1 q.val part X Y h)

theorem abs_singleForkMixedPartTest_le {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (A : ConnectedAppends D 2) (q : Level)
    (part : SingleForkMixedPartV4) (u : A.FirstChoice) (v : A.SecondChoice u) :
    |singleForkMixedPartTestV4 A q part u v| ≤ 48 :=
  mixedRankValue_abs_le (q := q) A clock mass (.part part) u v

theorem abs_singleForkRealizedMixedPart_le {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (S : SingleForkRealizedSourceV4 D)
    (part : SingleForkMixedPartV4) (q : Level) :
    |S.mixedPart part q| ≤ |sourcePrefactor D false| * (21 * (73 * 48)) := by
  let A := S.appends q
  let f := singleForkMixedPartTestV4 A q part
  have hInner (u : A.FirstChoice) :
      |withinMoveIntegral (D := D) (u.apply A.first).after (f u)| ≤ 73 * 48 := by
    let U := u.apply A.first
    have hu := Marked.withinMoveIntegral_abs_le (D := D) U.after (Nat.zero_lt_of_lt U.first.isLt)
      (f u) 48 (by norm_num) (abs_singleForkMixedPartTest_le clock mass A q part u)
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
    have hU : (U.arity : ℝ) ≤ 4 := by exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg U.arity) hU 2
    linarith only [hU, hs]
  have hBound := Marked.withinMoveIntegral_abs_le (D := D) A.base (by decide)
    (fun u => withinMoveIntegral (D := D) (u.apply A.first).after (f u))
    (73 * 48) (by norm_num) hInner
  change |sourcePrefactor D false * A.integral f| ≤ _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact hBound.trans_eq (by norm_num)

end SKUpper.Route
