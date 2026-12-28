module
public import SKUpper.Route.ProtectedPartitionMeasuredRows
public import SKUpper.Route.SupportedFiniteAdditivity
import all SKUpper.Route.ThermalPhaseSchedule
import all SKUpper.Route.SignedReusePhaseSchedule
import all SKUpper.Assemblies.III.PairedSignedPartition
import all SKUpper.Assemblies.III.PairedReservedFreshV6
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators

namespace SKUpper.Route

open ThermalPhaseSchedule (Exterior phaseFamily phaseAppends connected)
open Marked.NativeSchedule (AllGeometry scheduledRows)

open private ProtectedReuseChoiceV2.sum_reusePieces ProtectedReuseChoiceV2.connectedAppends_integral_neg
  from SKUpper.Assemblies.III.PairedSignedPartition
open private ThermalPhaseSchedule.moved ThermalPhaseSchedule.earlier ThermalPhaseSchedule.section_five_pos
  from SKUpper.Route.ThermalPhaseSchedule
open private SignedReusePhaseSchedule.later SignedReusePhaseSchedule.reuseTerm
  SignedReusePhaseSchedule.rankMask SignedReusePhaseSchedule.termMoment SignedReusePhaseSchedule.retimedMoment
  SignedReusePhaseSchedule.readout_of_append SignedReusePhaseSchedule.measurable_term
  SignedReusePhaseSchedule.termMoment_bound from SKUpper.Route.SignedReusePhaseSchedule
open private ReservedClassSeven.scalarSourceCumulant_abs_six from SKUpper.Assemblies.III.PairedReservedFreshV6
open private reservedSourceWeightBound from SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4

set_option backward.isDefEq.respectTransparency false

def reusePieceReadout {D : Trial} (F : ScheduledAppends D Exterior 4) (strict : Bool) (c : Fin 4) :
    ScheduledMoveRows.Readout F :=
  fun z u v => ProtectedReuseChoiceV2.reusePieces D z.val.1 z.val.2 (connected F z) strict c u v

private def pieceSign (strict : Bool) (c : Fin 4) : ℝ := if strict ∧ c = 3 then -1 else 1

private theorem pieceSign_abs (strict : Bool) (c : Fin 4) : |pieceSign strict c| = 1 := by
  unfold pieceSign
  split <;> norm_num

private theorem reusePieces_eq_signedTerm (D : Trial) (p q : Level) (A : ConnectedAppends D 4)
    (strict : Bool) (c : Fin 4) (u : A.FirstChoice) (v : A.SecondChoice u) :
    ProtectedReuseChoiceV2.reusePieces D p q A strict c u v =
      pieceSign strict c * SignedReusePhaseSchedule.reuseTerm D p q strict c (A.summand u v)
        u.creationRanks v.creationRanks := by
  have collapse : collapsedReuseMoment D p q A u v =
      SignedReusePhaseSchedule.retimedMoment D p q (A.summand u v) := rfl
  fin_cases c <;> cases strict <;>
    simp [ProtectedReuseChoiceV2.reusePieces, ProtectedReuseChoiceV2.repeatedPayoff, rawReuseMoment,
      pieceSign, SignedReusePhaseSchedule.reuseTerm, SignedReusePhaseSchedule.repeatMask,
      SignedReusePhaseSchedule.rankMask, SignedReusePhaseSchedule.termMoment, collapse, ite_self]
  split <;> simp_all

theorem reusePieces_abs_le {D : Trial} (scalar : PrivateForkGeometry.PrivateForkScalarRowOnV6 D)
    (p q : Level) (hp : p < 1) (A : ConnectedAppends D 4) (strict : Bool) (c : Fin 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) :
    |ProtectedReuseChoiceV2.reusePieces D p q A strict c u v| ≤ 6 * 72 := by
  rw [reusePieces_eq_signedTerm, abs_mul, pieceSign_abs, one_mul]
  unfold SignedReusePhaseSchedule.reuseTerm
  split
  · rw [abs_mul]
    exact mul_le_mul (ReservedClassSeven.scalarSourceCumulant_abs_six scalar _)
      (SignedReusePhaseSchedule.termMoment_bound D p q hp strict c _) (abs_nonneg _) (by norm_num)
  · norm_num

theorem reusePieceReadout_abs_le {D : Trial} (scalar : PrivateForkGeometry.PrivateForkScalarRowOnV6 D)
    {F : ScheduledAppends D Exterior 4} (strict : Bool) (c : Fin 4) (z : Exterior)
    (u : (connected F z).FirstChoice) (v : (connected F z).SecondChoice u) :
    |reusePieceReadout F strict c z u v| ≤ 6 * 72 :=
  reusePieces_abs_le scalar z.val.1 z.val.2 z.property.2.2 (connected F z) strict c u v

section Canonical

variable {D : Trial} {choices : SourceChoices D}
  {H : Marked.NativeSchedule.HistoryFamily Exterior 4}
  (J : Marked.NativeSchedule.RowIndex choices H)

private theorem canonical_measurable (g : AllGeometry choices) (hρ : 0 < D.ρ)
    (scalar : AdmissibleRow (responseScalarRow D)) (variance : Measurable (varianceMap D))
    (strict : Bool) (c : Fin 4) :
    Measurable (J.unweightedPayoff g (reusePieceReadout (Marked.NativeSchedule.pipeline choices g H) strict c)) := by
  let F := Marked.NativeSchedule.pipeline choices g H
  let f (p : J.secondFiber) := pieceSign strict c *
    SignedReusePhaseSchedule.reuseTerm D (SignedReusePhaseSchedule.later J p)
      (ThermalPhaseSchedule.earlier J p) strict c (ThermalPhaseSchedule.moved J p)
      (J.left.sample p.val.1.val.2).creationRanks (J.right.sample p.val.2).creationRanks
  have hm : Measurable f :=
    (SignedReusePhaseSchedule.measurable_term J hρ scalar variance strict c).const_mul _
  convert J.measurable_canonicalRead f hm using 1
  funext z
  by_cases hz : z ∈ J.canonicalDomain
  · let p := J.canonicalLift ⟨z,hz⟩
    have hp := J.canonicalLift_mem ⟨z,hz⟩
    have he : J.flatten p = z := J.flatten_canonicalLift ⟨z,hz⟩
    rw [Marked.NativeSchedule.RowIndex.unweightedPayoff, Set.indicator_of_mem hz, dite_eq_left hz]
    change _ = f p
    rw [← he]
    change ProtectedReuseChoiceV2.reusePieces D (SignedReusePhaseSchedule.later J p)
      (ThermalPhaseSchedule.earlier J p) (connected F p.val.1.val.1) strict c _ _ = f p
    rw [reusePieces_eq_signedTerm]
    change pieceSign strict c * SignedReusePhaseSchedule.reuseTerm D
      (SignedReusePhaseSchedule.later J p) (ThermalPhaseSchedule.earlier J p) strict c _
        (J.left.sample p.val.1.val.2).creationRanks
        ((J.row g).secondMove p.val.1.val.1 p.val.1.val.2 p.val.2).creationRanks = f p
    rw [SignedReusePhaseSchedule.secondRanks_flatten J g p hp.1]
    exact congrArg (pieceSign strict c * ·) (SignedReusePhaseSchedule.readout_of_append
      (SignedReusePhaseSchedule.later J p) (ThermalPhaseSchedule.earlier J p) strict c _ _
      (J.row_firstAppend_flatten g p hp.1) (J.row_secondAppend_flatten g p hp.1 hp.2))
  · simp [Marked.NativeSchedule.RowIndex.unweightedPayoff, hz]

theorem reusePieceReadout_measurable_canonical {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (g : AllGeometry choices) (strict : Bool) (c : Fin 4) :
    Measurable (J.unweightedPayoff g (reusePieceReadout (Marked.NativeSchedule.pipeline choices g H) strict c)) := by
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 domain
  exact canonical_measurable J g (ThermalPhaseSchedule.section_five_pos domain)
    scalar.admissible scalar.monotone.measurable strict c

end Canonical

private theorem density_abs_le {D : Trial} {F : ScheduledAppends D Exterior 4}
    (R : ScheduledMoveRows D F) (scalar : PrivateForkGeometry.PrivateForkScalarRowOnV6 D)
    (strict : Bool) (c : Fin 4) (i : Fin R.rowCount) (z : (Exterior × (ℝ × ℝ)) × (ℝ × ℝ)) :
    |R.density (reusePieceReadout F strict c) i z| ≤ 576 * (6 * 72) := by
  let C := R.cell i
  by_cases hz : z ∈ C.occupied
  · let u := C.firstMove z.1.1 z.1.2
    let v := C.secondMove z.1.1 z.1.2 z.2
    let M : Marked.SourceMoves D 4 := ⟨F.base z.1.1,F.first z.1.1,u,F.second z.1.1 u,v⟩
    unfold ScheduledMoveRows.density
    rw [Set.indicator_of_mem hz, abs_mul]
    exact mul_le_mul (reservedSourceWeightBound M) (reusePieceReadout_abs_le scalar strict c z.1.1 u v)
      (abs_nonneg _) (by norm_num)
  · unfold ScheduledMoveRows.density
    rw [Set.indicator_of_notMem hz, abs_zero]
    norm_num

theorem reusePieceRows {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (choices : SourceChoices D) (g : AllGeometry choices)
    (strict : Bool) (c : Fin 4) :
    (scheduledRows choices g (phaseFamily strict)).Supports
      (reusePieceReadout (phaseAppends choices g strict) strict c) := by
  let H := phaseFamily strict
  let R := scheduledRows choices g H
  let f := reusePieceReadout (phaseAppends choices g strict) strict c
  let _ := Fintype.ofFinite (Marked.NativeSchedule.RowIndex choices H)
  let e := Fintype.equivFin (Marked.NativeSchedule.RowIndex choices H)
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 domain
  have h (J : Marked.NativeSchedule.RowIndex choices H) :
      Measurable ((J.row g).occupied.indicator (fun z =>
        f z.1.1 ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2))) := by
    have hm := reusePieceReadout_measurable_canonical J domain g strict c
    convert hm.indicator J.measurableSet_occupied using 1
    funext z
    by_cases hz : z ∈ J.occupied
    · have hc := J.occupied_subset_canonicalDomain hz
      simp [Marked.NativeSchedule.RowIndex.row, Marked.NativeSchedule.RowIndex.unweightedPayoff, f, hz, hc]
      rfl
    · simp [Marked.NativeSchedule.RowIndex.row, hz]
  exact Marked.NativeSchedule.scheduledRows_supports_of_masked choices g H f
    (fun i => h (e.symm i)) (fun i => ⟨_, density_abs_le R scalar strict c i⟩)

theorem reusePieces_integral_sum_on_scheduledRows {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (choices : SourceChoices D) (g : AllGeometry choices)
    (strict : Bool) (z : Exterior) :
    let A := connected (phaseAppends choices g strict) z
    A.integral (ProtectedReuseChoiceV2.repeatedPayoff D A (fun _ _ => True) (rawReuseMoment D z.val.2 A)) =
      ∑ c : Fin 4, A.integral (ProtectedReuseChoiceV2.reusePieces D z.val.1 z.val.2 A strict c) := by
  let F := phaseAppends choices g strict
  let R := scheduledRows choices g (phaseFamily strict)
  let A := connected F z
  let total := protectedPartitionReadout F strict (.inr true)
  let parts := reusePieceReadout F strict
  have htotal : ScheduledMoveRows.nativeValue F total z =
      A.integral (ProtectedReuseChoiceV2.repeatedPayoff D A (fun _ _ => True) (rawReuseMoment D z.val.2 A)) := by
    change A.integral (total z) = _
    exact congrArg A.integral (funext fun u => funext fun v => protectedPartitionReadout_repeated (F := F) strict z u v)
  have hsum := R.nativeValue_finset_of_supported total parts Finset.univ
    (protectedPartitionNativeRows domain choices g strict (.inr true))
    (fun c _ => reusePieceRows domain choices g strict c) (by
      intro i y _ _
      dsimp only
      rw [show total y.1.1 _ _ = ProtectedReuseChoiceV2.repeatedPayoff D (connected F y.1.1)
        (fun _ _ => True) (rawReuseMoment D y.1.1.val.2 (connected F y.1.1)) _ _ from
        protectedPartitionReadout_repeated strict y.1.1 _ _]
      exact (ProtectedReuseChoiceV2.sum_reusePieces D y.1.1.val.1 y.1.1.val.2
        (connected F y.1.1) strict _ _).symm) z
  exact htotal.symm.trans hsum

theorem rawReuse_partition_on_scheduledRows {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (choices : SourceChoices D) (g : AllGeometry choices)
    (strict : Bool) (z : Exterior) :
    let p := z.val.1
    let q := z.val.2
    let A := connected (phaseAppends choices g strict) z
    rawReuseValue D A (fun _ _ => True) (rawReuseMoment D q A) =
      firstCrossingReuseWith D p q A + secondCrossingReuseWith D p q A +
        (if strict then offStripReuseWith D p q A (collapsedReuseMoment D p q A) -
          offStripReuseWith D p q A (fun u v => collapsedReuseMoment D p q A u v -
            rawReuseMoment D q A u v) else offStripReuseWith D p q A (rawReuseMoment D q A)) := by
  let p := z.val.1
  let q := z.val.2
  let A := connected (phaseAppends choices g strict) z
  have hsum := reusePieces_integral_sum_on_scheduledRows domain choices g strict z
  have h₀ : sourcePrefactor D true *
      A.integral (ProtectedReuseChoiceV2.reusePieces D p q A strict 0) = firstCrossingReuseWith D p q A := rfl
  have h₁ : sourcePrefactor D true *
      A.integral (ProtectedReuseChoiceV2.reusePieces D p q A strict 1) = secondCrossingReuseWith D p q A := rfl
  calc
    _ = ∑ i : Fin 4, sourcePrefactor D true * A.integral (ProtectedReuseChoiceV2.reusePieces D p q A strict i) := by
      rw [← Finset.mul_sum, ← hsum]
      rfl
    _ = _ := by
      rw [Fin.sum_univ_four, h₀, h₁]
      cases strict
      · have h₂ : sourcePrefactor D true * A.integral (ProtectedReuseChoiceV2.reusePieces D p q A false 2) =
            offStripReuseWith D p q A (rawReuseMoment D q A) := rfl
        have h₃ : A.integral (ProtectedReuseChoiceV2.reusePieces D p q A false 3) = 0 := by
          change A.integral (fun _ _ => 0) = 0
          simp [ConnectedAppends.integral, withinMoveIntegral, rankedSourceEvaluation]
        simp [h₂, h₃, add_assoc]
        rfl
      · have h₂ : sourcePrefactor D true * A.integral (ProtectedReuseChoiceV2.reusePieces D p q A true 2) =
            offStripReuseWith D p q A (collapsedReuseMoment D p q A) := rfl
        have h₃ : sourcePrefactor D true * A.integral (ProtectedReuseChoiceV2.reusePieces D p q A true 3) =
            -offStripReuseWith D p q A (fun u v => collapsedReuseMoment D p q A u v - rawReuseMoment D q A u v) := by
          change sourcePrefactor D true * A.integral (fun u v => -ProtectedReuseChoiceV2.repeatedPayoff D A
            (fun u v => ¬isCrossing D p q u.creationRanks ∧ ¬isCrossing D p q v.creationRanks)
            (fun u v => collapsedReuseMoment D p q A u v - rawReuseMoment D q A u v) u v) = _
          rw [ProtectedReuseChoiceV2.connectedAppends_integral_neg, mul_neg]
          rfl
        simp [h₂, h₃, sub_eq_add_neg, add_assoc]
        rfl

end SKUpper.Route
