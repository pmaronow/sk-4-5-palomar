module
public import SKUpper.Route.RestorationSlopeScheduled
public import SKUpper.Route.RestorationNativeSections
import SKUpper.MarkedAdapters.ActualMarkedHeatV4
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import all SKUpper.Route.RestorationSlopeTransport
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import all SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped BigOperators

namespace SKUpper.Route.RestorationSlope
open Marked.NativeSchedule
open RestorationNative (Protection)

open private packetTerminalIntegral_relabel from
  SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
open private withinMoveIntegral_relabel forkBase_relabel from
  SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
open private identityRelabel from SKUpper.Route.RestorationSlopeTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem value_eq_of_relabel {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {X Y : SplitRawTreeTest D}
    (R : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton)
    (hs : ∀ σ, X.scalarTest (σ ∘ R.spin) = Y.scalarTest σ)
    (hr : ∀ σ, X.restTest (σ ∘ R.spin) = Y.restTest σ)
    (t : ℝ) : X.value t = Y.value t := by
  have eq (ζ : SourceParameters) (P : SourceTest D X.arity) (Q : SourceTest D Y.arity)
      (h : ∀ σ, P (σ ∘ R.spin) = Q σ) :
      originalTestValue D ζ X.history.original P = originalTestValue D ζ Y.history.original Q :=
    packetTerminalIntegral_relabel _ ((Marked.physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 ζ)
      _ _ R.spin (skeleton_meets R) P Q h
  exact congrArg₂ (· * ·) (eq _ _ _ hs) (eq _ _ _ hr)

private theorem evaluate_eq_of_relabel {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {X Y : SplitRawTreeTest D}
    (hX : 0 < X.arity) (R : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton)
    (F : AddressedSource D X.history) (G : AddressedSource D Y.history)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (hs : ∀ σ, X.scalarTest (σ ∘ R.spin) = Y.scalarTest σ)
    (hr : ∀ σ, X.restTest (σ ∘ R.spin) = Y.restTest σ)
    (color : Fin 2) (full : Bool) (t : ℝ) :
    evaluate X F color full t = evaluate Y G color full t := by
  unfold evaluate
  rw [value_eq_of_relabel dom R hs hr t,
    (splitIndependent_integrable_on_source dom F hF color full t).2,
    (splitIndependent_integrable_on_source dom G hG color full t).2]
  apply congrArg (· + _)
  rw [← withinMoveIntegral_relabel R]
  apply ReservedWithinMoveAEV6.integral_congr
  apply (reservedWithinMove_ae_legalV9 D X.history hX).mono
  intro v hv
  exact insertedValue_eq_of_appendRelabel dom (reservedCanonicalMoveRelabelV9 R F G hF hG v hv)
    hs hr color full t

private theorem term_eq_of_labels {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    {k : ℕ} {H J : HistoryTree k} {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (R : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton)
    (old : ∀ i, R.spin (X.original i) = Y.original i)
    (first : (R.spin X.first.1,R.spin X.first.2) = Y.first)
    (second : (R.spin X.second.1,R.spin X.second.2) = Y.second)
    (left right : Fin k) (protect : Protection k) (t : ℝ) :
    term D A left right protect t X = term D A left right protect t Y := by
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 dom.2.2
  let retime {n : ℕ} (G : OriginalTree n) : OriginalTree n :=
    { G with level := varianceMap D ∘ G.level
             schedule := ⟨scalar.monotone.comp_antitone G.schedule.1,
               by rw [Function.comp_apply,G.schedule.2.1,scalar.one],
               by rw [Function.comp_apply,G.schedule.2.2,scalar.zero]⟩ }
  have pairs (b : Fin 3) :
      (R.spin (X.pair left right b).1,R.spin (X.pair left right b).2) = Y.pair left right b := by
    fin_cases b
    · exact Prod.ext (old left) (old right)
    · exact first
    · exact second
  have moment (B : Finset (Fin 3)) : scalarPairMoment D X left right B = scalarPairMoment D Y left right B := by
    let P (σ : Fin X.arity → Configuration 1) :=
      ∏ b ∈ B, Paper.spinSign (σ (X.pair left right b).1 0) * Paper.spinSign (σ (X.pair left right b).2 0)
    let Q (σ : Fin Y.arity → Configuration 1) :=
      ∏ b ∈ B, Paper.spinSign (σ (Y.pair left right b).1 0) * Paper.spinSign (σ (Y.pair left right b).2 0)
    refine packetTerminalIntegral_relabel _ scalar.admissible
      (retime X.history.original) (retime Y.history.original) R.spin
      (fun i j => congrArg (varianceMap D) (skeleton_meets R i j)) P Q ?_
    intro σ
    apply Finset.prod_congr rfl
    intro b _
    simp only [Function.comp_apply]
    rw [show R.spin (X.pair left right b).1 = (Y.pair left right b).1 from congrArg Prod.fst (pairs b),
      show R.spin (X.pair left right b).2 = (Y.pair left right b).2 from congrArg Prod.snd (pairs b)]
  have hc : scalarSourceCumulant D X left right = scalarSourceCumulant D Y left right := by
    simp only [scalarSourceCumulant,moment]
  have hfirst := skeleton_meets R X.first.1 X.first.2
  have hsecond := skeleton_meets R X.second.1 X.second.2
  rw [first] at hfirst
  rw [second] at hsecond
  have ha : R.spin X.first.1 = Y.first.1 := congrArg Prod.fst first
  have hb : R.spin X.first.2 = Y.first.2 := congrArg Prod.snd first
  have hc' : R.spin X.second.1 = Y.second.1 := congrArg Prod.fst second
  have hd : R.spin X.second.2 = Y.second.2 := congrArg Prod.snd second
  have hRest (σ : Fin Y.arity → SourceSpin D) :
      appendRestMoment X false (σ ∘ R.spin) = appendRestMoment Y false σ := by
    change restoredDefect D false (pairMeet X.history.original X.first)
        (σ (R.spin X.first.1)) (σ (R.spin X.first.2)) *
      restoredDefect D false (pairMeet X.history.original X.second)
        (σ (R.spin X.second.1)) (σ (R.spin X.second.2)) = _
    rw [hfirst,hsecond,ha,hb,hc',hd]
    rfl
  have hX : 0 < X.arity := Nat.zero_lt_of_lt X.first.1.isLt
  unfold term
  rw [hc]
  apply congrArg (_ * ·)
  cases protect with
  | none =>
    simp only [factorSlope,splitJet_one_eq]
    exact congrArg (_ * ·) (evaluate_eq_of_relabel dom (X := restFactor X) (Y := restFactor Y)
      hX R _ _ (g _ _) (g _ _) (fun _ => rfl) hRest 1 false t)
  | some u =>
    obtain ⟨q,i,j⟩ := u
    have clip (σ : Fin Y.arity → SourceSpin D) :
        (protectedFactor (D := D) X q i j).restTest (σ ∘ R.spin) =
          (protectedFactor (D := D) Y q i j).restTest σ := by
      simp only [protectedFactor,Function.comp_apply,old]
    have prod (σ : Fin Y.arity → SourceSpin D) :
        (combinedFactor (D := D) X q i j).restTest (σ ∘ R.spin) =
          (combinedFactor (D := D) Y q i j).restTest σ := by
      exact congrArg₂ (· * ·) (clip σ) (hRest σ)
    have mP := value_eq_of_relabel dom (X := restFactor X) (Y := restFactor Y) R (fun _ => rfl) hRest t
    have mA := value_eq_of_relabel dom (X := protectedFactor X q i j) (Y := protectedFactor Y q i j)
      R (fun _ => rfl) clip t
    have eP := evaluate_eq_of_relabel dom (X := restFactor X) (Y := restFactor Y)
      hX R _ _ (g _ _) (g _ _) (fun _ => rfl) hRest 1 false t
    have eA := evaluate_eq_of_relabel dom (X := protectedFactor X q i j) (Y := protectedFactor Y q i j)
      hX R _ _ (g _ _) (g _ _) (fun _ => rfl) clip 1 false t
    have eB := evaluate_eq_of_relabel dom (X := combinedFactor X q i j) (Y := combinedFactor Y q i j)
      hX R _ _ (g _ _) (g _ _) (fun _ => rfl) prod 1 false t
    simp only [factorSlope,splitJet_one_eq,splitJet_two_eq,mP,mA,eP,eA,eB]

private theorem integral_eq_of_relabel {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    {k : ℕ} (C E : ConnectedAppends D k) (left right : Fin k)
    (protect : Protection k) (t : ℝ) (R : ReservedSkeletonRelabelV7 C.base.skeleton E.base.skeleton)
    (names : ∀ i, R.spin i = i) :
    C.integral (fun u v => term D A left right protect t (C.summand u v)) =
      E.integral (fun u v => term D A left right protect t (E.summand u v)) := by
  unfold ConnectedAppends.integral
  rw [← withinMoveIntegral_relabel R]
  apply ReservedWithinMoveAEV6.integral_congr
  apply (reservedWithinMove_ae_legalV9 D C.base (Nat.zero_lt_of_lt left.isLt)).mono
  intro u hu
  let u' := u.mapNamesV6 R.spin R.rankEquiv
  let U := reservedCanonicalMoveRelabelV9 R C.first E.first C.firstGeometry E.firstGeometry u hu
  change withinMoveIntegral (D := D) (u.apply C.first).after (fun v =>
      term D A left right protect t (C.summand u v)) =
    withinMoveIntegral (D := D) (u'.apply E.first).after (fun v =>
      term D A left right protect t (E.summand u' v))
  rw [← withinMoveIntegral_relabel U.geometry]
  apply ReservedWithinMoveAEV6.integral_congr
  apply (reservedWithinMove_ae_legalV9 D (u.apply C.first).after
    (Nat.zero_lt_of_lt (u.apply C.first).first.isLt)).mono
  intro v hv
  let v' := v.mapNamesV6 U.geometry.spin U.geometry.rankEquiv
  let V := reservedCanonicalMoveRelabelV9 U.geometry (C.second u) (E.second u')
    (C.secondGeometry u) (E.secondGeometry u') v hv
  let X := C.summand u v
  let Y := E.summand u' v'
  have hOld (i : Fin k) : V.geometry.spin (X.original i) = Y.original i := by
    change V.geometry.spin ((v.apply (C.second u)).keep.spin ((u.apply C.first).keep.spin i)) = _
    rw [V.keepSpin,U.keepSpin,names]
    rfl
  have hFirst : (V.geometry.spin X.first.1,V.geometry.spin X.first.2) = Y.first :=
    Prod.ext ((V.keepSpin _).trans (congrArg (v'.apply (E.second u')).keep.spin U.first))
      ((V.keepSpin _).trans (congrArg (v'.apply (E.second u')).keep.spin U.second))
  have hSecond : (V.geometry.spin X.second.1,V.geometry.spin X.second.2) = Y.second :=
    Prod.ext V.first V.second
  exact term_eq_of_labels dom g V.geometry hOld hFirst hSecond left right protect t

private def baseRelabel {k : ℕ} {H J : HistoryTree k} (h : H = J) :
    ReservedSkeletonRelabelV7 H.skeleton J.skeleton := by
  cases h
  exact identityRelabel H

private theorem baseRelabel_spin {k : ℕ} {H J : HistoryTree k} (h : H = J) (i : Fin k) :
    (baseRelabel h).spin i = i := by
  cases h
  rfl

theorem integral_eq_on_same_base {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    {k : ℕ} (C E : ConnectedAppends D k) (left right : Fin k)
    (protect : Protection k) (t : ℝ) (h : C.base = E.base) :
    C.integral (fun u v => term D A left right protect t (C.summand u v)) =
      E.integral (fun u v => term D A left right protect t (E.summand u v)) :=
  integral_eq_of_relabel dom g C E left right protect t (baseRelabel h) (baseRelabel_spin h)

theorem singleForkSlope_measurable {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (t : ℝ) :
    Measurable (fun p : SingleForkExterior => quadraticRestorationSlope D .oneOriginal p.val p.val t false) := by
  have available : Nonempty (realizedChoices D) := by
    obtain ⟨A,a,_⟩ := Marked.realizedRankFamilyV4 D K tag dom
    exact ⟨⟨A,a⟩⟩
  let A := Classical.choice available
  let g : AllGeometry A.val := fun k H => (A.property k H (history_arity_pos H)).1
  have hm := (integral_measurable (F := singleForkFamily) dom g 0 1 none t).const_mul
    (sourcePrefactor D false)
  convert hm using 1
  funext p
  let packet := singleForkScheduledChoice A.val g p
  have selected : Nonempty (singleForkAppendsChoice D p.val) := ⟨packet⟩
  obtain ⟨R,names,_⟩ := forkBase_relabel Marked.compensatedSourcePrunedRecordV3.2.1
    p.property.1 p.property.2 (Classical.choice selected) packet
  simp only [quadraticRestorationSlope,chooseSourceValue,dite_eq_left available,dite_eq_left selected]
  exact congrArg (sourcePrefactor D false * ·)
    (integral_eq_of_relabel dom g (Classical.choice selected).val packet.val 0 1 none t R names)

end SKUpper.Route.RestorationSlope
