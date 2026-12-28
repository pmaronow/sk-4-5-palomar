module
public import SKUpper.Assemblies.III.RouteSingleForkSiteMoment
public import SKUpper.Route.RestorationNativeConsumer
import all SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
import all SKUpper.Route.ScheduledSignedOuterSections
import all SKUpper.Route.ScheduledSignedSections
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open Marked.NativeSchedule
open PrivateForkGeometry (withinMoveSectionTestsV6 withinMoveRankedIntegrableV6_of_bounded_sections)
open private joinedAppend measurable_rowScalar measurable_rowPhysical
  from SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
open private measurable_signedInner_slot signedInner from SKUpper.Route.ScheduledSignedOuterSections
open private rankedSections_of_borel from SKUpper.Route.ScheduledSignedSections

def singleForkSitePhysicalReadout {D : Trial} {choices : SourceChoices D} (g : AllGeometry choices) :
    ScheduledMoveRows.Readout (Marked.NativeSchedule.pipeline choices g singleForkFamily) :=
  fun x u v => singleForkRawTestV4 (D := D) ((singleForkScheduledChoice choices g x).val.summand u v)

private theorem actualPayoff_eq_of_append {D : Trial} {H : HistoryTree 2}
    {A A' : AddressedAppend H} {B : AddressedAppend A.after} {B' : AddressedAppend A'.after}
    (h₁ : A = A') (h₂ : HEq B B') :
    singleForkRawTestV4 (D := D) (joinedAppend A B) =
      singleForkRawTestV4 (D := D) (joinedAppend A' B') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

theorem measurable_singleForkSitePhysicalReadout {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D} (g : AllGeometry choices)
    (J : Marked.NativeSchedule.RowIndex choices singleForkFamily) :
    Measurable (J.unweightedPayoff g (singleForkSitePhysicalReadout g)) := by
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 dom.2.2
  let f (p : J.secondFiber) := singleForkRawTestV4 (D := D)
    (joinedAppend (J.firstCell.append p.val.1) (J.secondCell.append p))
  have hf : Measurable f :=
    (measurable_rowScalar J scalar.admissible scalar.monotone.measurable).mul (measurable_rowPhysical J)
  convert J.measurable_canonicalRead f hf using 1
  funext z
  by_cases hz : z ∈ J.canonicalDomain
  · let p := J.canonicalLift ⟨z,hz⟩
    have hp := J.canonicalLift_mem ⟨z,hz⟩
    have he : J.flatten p = z := J.flatten_canonicalLift ⟨z,hz⟩
    rw [Marked.NativeSchedule.RowIndex.unweightedPayoff, indicator_of_mem hz, dite_eq_left hz]
    change _ = f p
    rw [← he]
    exact actualPayoff_eq_of_append (J.row_firstAppend_flatten g p hp.1)
      (J.row_secondAppend_flatten g p hp.1 hp.2)
  · simp [Marked.NativeSchedule.RowIndex.unweightedPayoff,hz]

private theorem singleForkSitePhysicalReadout_abs_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D} (g : AllGeometry choices)
    (x : SingleForkExterior) (u : _) (v : _) :
    |singleForkSitePhysicalReadout g x u v| ≤ 24 := by
  let X := (singleForkScheduledChoice choices g x).val.summand u v
  have hs := activeScalarCumulant_abs_le_sixV3 Marked.normalizedRowLawsV3.1
    Marked.trialVarianceTransportV4 dom X 0 1
  have hp := Marked.physicalSourceMoment_one_abs_le_four D X 0 1
  change |scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1)| ≤ 24
  rw [abs_mul]
  exact (mul_le_mul hs hp (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem singleForkSitePhysicalSections {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {choices : SourceChoices D} (g : AllGeometry choices)
    (x : SingleForkExterior) :
    let A := (singleForkScheduledChoice choices g x).val
    let f := singleForkSitePhysicalReadout g x
    (∀ u : A.FirstChoice,
      RankedSourceIntegrable D (u.apply A.first).after.skeleton (withinMoveSectionTestsV6 (f u))) ∧
    RankedSourceIntegrable D A.base.skeleton
      (withinMoveSectionTestsV6 fun u => withinMoveIntegral (D := D) (u.apply A.first).after (f u)) := by
  intro A f
  have hm (J : Marked.NativeSchedule.RowIndex choices singleForkFamily) :
      Measurable (J.unweightedPayoff g (singleForkSitePhysicalReadout g)) :=
    measurable_singleForkSitePhysicalReadout dom g J
  have hb (y : SingleForkExterior) (u : _) (v : _) : |singleForkSitePhysicalReadout g y u v| ≤ 24 :=
    singleForkSitePhysicalReadout_abs_le dom g y u v
  constructor
  · intro u
    exact withinMoveRankedIntegrableV6_of_bounded_sections _ (by norm_num) (hb x u)
      (scheduledSignedFixedFirstSections_of_rawRows g singleForkFamily _ hm x u)
  · let inner := signedInner g singleForkFamily (singleForkSitePhysicalReadout g) x
    have hPair : Measurable (fun w : ℝ × ℝ => (x,w)) := measurable_const.prodMk measurable_id
    have hSlots (l : MoveSlot A.base.vertices 2) : Measurable (fun w => inner (l.sample w)) := by
      simpa only [Function.comp_def,inner] using
        (measurable_signedInner_slot g singleForkFamily _ hm l).comp hPair
    have hBorel := fusionUnitMoveMeasurable_of_slotMeasurable (D := D) A.base inner hSlots
    apply withinMoveRankedIntegrableV6_of_bounded_sections A.base (B := 1752) (by norm_num)
      _ (rankedSections_of_borel A.base inner hBorel)
    intro u
    let U := u.apply A.first
    have h := reservedWithinMoveIntegral_abs_leV4 (D := D) U.after
      (Nat.zero_lt_of_lt U.first.isLt) (f u) (show 0 ≤ (24 : ℝ) by norm_num) (fun v _ => hb x u v)
    refine h.trans ?_
    have arity : (U.arity : ℝ) ≤ 4 := by
      exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
    have hh : 4 * (U.arity : ℝ)^2 + 2 * U.arity + 1 ≤ 73 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) U.arity) (sub_nonneg.mpr arity)]
    linarith

end SKUpper.Route
