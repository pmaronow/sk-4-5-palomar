module
public import SKUpper.Route.RestorationSlopeEvaluation
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import all SKUpper.Route.RestorationNativeSections
import all SKUpper.Route.ScheduledSignedOuterSections
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
namespace SKUpper.Route.RestorationSlope

open Marked.NativeSchedule
open RestorationNative (Protection)
open private RestorationNative.moved RestorationNative.old
  RestorationNative.rest_measurable RestorationNative.scalar_measurable
  RestorationNative.joined from SKUpper.Route.RestorationNativeSections
open private SKUpper.Route.measurable_withinMove_on_shape
  SKUpper.Route.measurable_signedInner_slot SKUpper.Route.signedInner
  from SKUpper.Route.ScheduledSignedOuterSections

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def restFactor {D : Trial} {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) :
    SplitRawTreeTest D :=
  ⟨X.arity,X.history,fun _ => 1,appendRestMoment X false⟩

def protectedFactor {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (q : Level) (i j : Fin k) : SplitRawTreeTest D :=
  ⟨X.arity,X.history,fun _ => 1,fun σ =>
    rawProtectedTest D q false (σ (X.original i)) (σ (X.original j))⟩

def combinedFactor {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (q : Level) (i j : Fin k) : SplitRawTreeTest D :=
  ⟨X.arity,X.history,fun _ => 1,fun σ =>
    (protectedFactor (D := D) X q i j).restTest σ * (restFactor (D := D) X).restTest σ⟩

def factorSlope (D : Trial) (choices : SourceChoices D) {k : ℕ} {H : HistoryTree k}
    (protect : Protection k) (t : ℝ) (X : ConnectedSummand H) : ℝ :=
  let P : SplitRawTreeTest D := restFactor X
  match protect with
  | none => splitSourceJet choices t false [1] [P]
  | some (q,i,j) =>
    splitSourceJet choices t false [1] [combinedFactor X q i j] -
      splitSourceJet choices t false [1] [protectedFactor X q i j,P]

def term (D : Trial) (choices : SourceChoices D) {k : ℕ} {H : HistoryTree k}
    (left right : Fin k) (protect : Protection k) (t : ℝ) (X : ConnectedSummand H) : ℝ :=
  scalarSourceCumulant D X left right * factorSlope D choices protect t X

section Rows

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)

private abbrev OnOutput := @SplitTestOn J.secondFiber _ J.secondCell.template.arity D J.secondCell.output

private def restOnOutput : OnOutput J :=
  ⟨fun _ => 1,fun z => appendRestMoment (RestorationNative.moved J z.1) false z.2,
    measurable_const,RestorationNative.rest_measurable J⟩

private def protectedOnOutput (q : Level) (i j : Fin k) : OnOutput J :=
  ⟨fun _ => 1,fun z => rawProtectedTest D q false (z.2 (RestorationNative.old J i)) (z.2 (RestorationNative.old J j)),
    measurable_const, (measurable_of_finite (fun σ : Fin J.secondCell.template.arity → SourceSpin D =>
      rawProtectedTest D q false (σ (RestorationNative.old J i)) (σ (RestorationNative.old J j)))).comp measurable_snd⟩

private def combinedOnOutput (q : Level) (i j : Fin k) : OnOutput J :=
  ⟨fun _ => 1,fun z => (protectedOnOutput J q i j).rest z * (restOnOutput J).rest z,
    measurable_const,(protectedOnOutput J q i j).rest_borel.mul (restOnOutput J).rest_borel⟩

set_option backward.isDefEq.respectTransparency true in

private theorem term_measurable_onFiber {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (g : AllGeometry choices) (left right : Fin k)
    (protect : Protection k) (t : ℝ) :
    Measurable (fun p : J.secondFiber => term D choices left right protect t (RestorationNative.moved J p)) := by
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 dom.2.2
  have hs := RestorationNative.scalar_measurable J scalar.admissible scalar.monotone.measurable left right
  have hpos := Nat.zero_lt_of_lt J.secondCell.template.first.isLt
  let P := restOnOutput J
  let evaluateOn (S : OnOutput J) (p : J.secondFiber) :=
    evaluate (S.test p) (choices J.secondCell.template.arity (J.secondCell.output.history p)) 1 false t
  have hEvaluate (S : OnOutput J) : Measurable (evaluateOn S) :=
    evaluate_measurable (I := J.secondFiber) (F := J.secondCell.output) dom g S hpos 1 false t
  have hP := hEvaluate P
  cases protect with
  | none =>
    have he (p : J.secondFiber) :
        factorSlope D choices none t (RestorationNative.moved J p) =
          (incidentVariance D / 2) * evaluateOn P p := by
      rw [factorSlope,splitJet_one_eq]
      rfl
    simp only [term,he]
    exact hs.mul (hP.const_mul _)
  | some x =>
    obtain ⟨q,i,j⟩ := x
    let A := protectedOnOutput J q i j
    let B := combinedOnOutput J q i j
    have hA := hEvaluate A
    have hB := hEvaluate B
    have hV := P.value_measurable dom t
    have hW := A.value_measurable dom t
    have he (p : J.secondFiber) :
        factorSlope D choices (some (q,i,j)) t (RestorationNative.moved J p) =
          (incidentVariance D / 2) * evaluateOn B p -
            (incidentVariance D / 2) *
              ((P.test p).value t * evaluateOn A p + (A.test p).value t * evaluateOn P p) := by
      rw [factorSlope,splitJet_one_eq,splitJet_two_eq]
      rfl
    simp only [term,he]
    exact hs.mul
      ((hB.const_mul (incidentVariance D / 2)).sub
        (((hV.mul hA).add (hW.mul hP)).const_mul (incidentVariance D / 2)))

def readout (g : AllGeometry choices) (left right : Fin k) (protect : Protection k) (t : ℝ) :
    ScheduledMoveRows.Readout (pipeline choices g F) :=
  fun x u v => term D choices left right protect t ((connectedAt choices g F x).summand u v)

private theorem term_eq_of_append (left right : Fin k) (protect : Protection k) (t : ℝ)
    {H : HistoryTree k} {A A' : AddressedAppend H} {B : AddressedAppend A.after}
    {B' : AddressedAppend A'.after} (h₁ : A = A') (h₂ : HEq B B') :
    term D choices left right protect t (RestorationNative.joined A B) = term D choices left right protect t (RestorationNative.joined A' B') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

theorem rawReadout_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (g : AllGeometry choices) (left right : Fin k)
    (protect : Protection k) (t : ℝ) :
    Measurable (J.unweightedPayoff g (readout g left right protect t)) := by
  let f := fun p : J.secondFiber => term D choices left right protect t (RestorationNative.moved J p)
  convert J.measurable_canonicalRead f (term_measurable_onFiber J dom g left right protect t) using 1
  funext z
  by_cases hz : z ∈ J.canonicalDomain
  · let p := J.canonicalLift ⟨z,hz⟩
    have hp := J.canonicalLift_mem ⟨z,hz⟩
    have he : J.flatten p = z := J.flatten_canonicalLift ⟨z,hz⟩
    rw [RowIndex.unweightedPayoff, Set.indicator_of_mem hz, dite_eq_left hz]
    change _ = f p
    rw [← he]
    exact term_eq_of_append (choices := choices) left right protect t
      (J.row_firstAppend_flatten g p hp.1) (J.row_secondAppend_flatten g p hp.1 hp.2)
  · simp [RowIndex.unweightedPayoff,hz]

theorem integral_measurable {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (g : AllGeometry choices) (left right : Fin k)
    (protect : Protection k) (t : ℝ) :
    Measurable (fun x => (connectedAt choices g F x).integral (readout g left right protect t x)) := by
  let f := readout (F := F) g left right protect t
  have hm (J : RowIndex choices F) : Measurable (J.unweightedPayoff g f) :=
    rawReadout_measurable J dom g left right protect t
  exact measurable_withinMove_on_shape D F.scheduledSkeleton (Nat.zero_lt_of_lt left.isLt)
    (signedInner g F f) (measurable_signedInner_slot g F f hm)

end Rows

end SKUpper.Route.RestorationSlope
