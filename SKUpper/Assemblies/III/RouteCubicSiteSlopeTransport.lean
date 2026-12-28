module
public import SKUpper.Assemblies.III.RouteCubicSiteSlope
public import SKUpper.Route.RestorationSlopeExteriorTerms
import all SKUpper.Route.RestorationSlopeChoice
import all SKUpper.Route.RestorationSlopeTransport
import all SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper
open scoped BigOperators
namespace SKUpper.Route.CubicSite

open Marked.NativeSchedule
open RestorationNative (Protection)
open RestorationSlope (skeleton_meets splitJet_one_eq splitJet_two_eq)
open RestorationSlopeExterior (term restFactor combinedFactor factorSlope)
open private packetTerminalIntegral_relabel from
  SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
open private withinMoveIntegral_relabel from
  SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
open private RestorationSlope.value_eq_of_relabel RestorationSlope.evaluate_eq_of_relabel from
  SKUpper.Route.RestorationSlopeChoice
open private RestorationSlope.identityRelabel from SKUpper.Route.RestorationSlopeTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem term_eq_of_labels {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    {k : ℕ} {H J : HistoryTree k} {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (R : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton)
    (old : ∀ i, R.spin (X.original i) = Y.original i)
    (first : (R.spin X.first.1,R.spin X.first.2) = Y.first)
    (second : (R.spin X.second.1,R.spin X.second.2) = Y.second)
    (left right : Fin k) (protect : Protection k) (t : ℝ) (full : Bool) :
    term D A left right protect t full X = term D A left right protect t full Y := by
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
      appendRestMoment X full (σ ∘ R.spin) = appendRestMoment Y full σ := by
    change restoredDefect D full (pairMeet X.history.original X.first)
        (σ (R.spin X.first.1)) (σ (R.spin X.first.2)) *
      restoredDefect D full (pairMeet X.history.original X.second)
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
    exact congrArg (_ * ·) (RestorationSlope.evaluate_eq_of_relabel dom (X := restFactor X full) (Y := restFactor Y full)
      hX R _ _ (g _ _) (g _ _) (fun _ => rfl) hRest 1 full t)
  | some u =>
    obtain ⟨q,i,j⟩ := u
    have clip (σ : Fin Y.arity → SourceSpin D) :
        (RestorationSlopeExterior.protectedFactor (D := D) X q i j full).restTest (σ ∘ R.spin) =
          (RestorationSlopeExterior.protectedFactor (D := D) Y q i j full).restTest σ := by
      simp only [RestorationSlopeExterior.protectedFactor,Function.comp_apply,old]
    have prod (σ : Fin Y.arity → SourceSpin D) :
        (combinedFactor (D := D) X q i j full).restTest (σ ∘ R.spin) =
          (combinedFactor (D := D) Y q i j full).restTest σ := by
      exact congrArg₂ (· * ·) (clip σ) (hRest σ)
    have mP := RestorationSlope.value_eq_of_relabel dom (X := restFactor X full) (Y := restFactor Y full) R (fun _ => rfl) hRest t
    have mA := RestorationSlope.value_eq_of_relabel dom (X := RestorationSlopeExterior.protectedFactor X q i j full) (Y := RestorationSlopeExterior.protectedFactor Y q i j full)
      R (fun _ => rfl) clip t
    have eP := RestorationSlope.evaluate_eq_of_relabel dom (X := restFactor X full) (Y := restFactor Y full)
      hX R _ _ (g _ _) (g _ _) (fun _ => rfl) hRest 1 full t
    have eA := RestorationSlope.evaluate_eq_of_relabel dom (X := RestorationSlopeExterior.protectedFactor X q i j full) (Y := RestorationSlopeExterior.protectedFactor Y q i j full)
      hX R _ _ (g _ _) (g _ _) (fun _ => rfl) clip 1 full t
    have eB := RestorationSlope.evaluate_eq_of_relabel dom (X := combinedFactor X q i j full) (Y := combinedFactor Y q i j full)
      hX R _ _ (g _ _) (g _ _) (fun _ => rfl) prod 1 full t
    simp only [factorSlope,splitJet_one_eq,splitJet_two_eq,mP,mA,eP,eA,eB]

private theorem integral_eq_of_relabel {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    {k : ℕ} (C E : ConnectedAppends D k) (left right : Fin k)
    (protect : Protection k) (t : ℝ) (full : Bool) (R : ReservedSkeletonRelabelV7 C.base.skeleton E.base.skeleton)
    (names : ∀ i, R.spin i = i) :
    C.integral (fun u v => term D A left right protect t full (C.summand u v)) =
      E.integral (fun u v => term D A left right protect t full (E.summand u v)) := by
  unfold ConnectedAppends.integral
  rw [← withinMoveIntegral_relabel R]
  apply ReservedWithinMoveAEV6.integral_congr
  apply (reservedWithinMove_ae_legalV9 D C.base (Nat.zero_lt_of_lt left.isLt)).mono
  intro u hu
  let u' := u.mapNamesV6 R.spin R.rankEquiv
  let U := reservedCanonicalMoveRelabelV9 R C.first E.first C.firstGeometry E.firstGeometry u hu
  change withinMoveIntegral (D := D) (u.apply C.first).after (fun v =>
      term D A left right protect t full (C.summand u v)) =
    withinMoveIntegral (D := D) (u'.apply E.first).after (fun v =>
      term D A left right protect t full (E.summand u' v))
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
  exact term_eq_of_labels dom g V.geometry hOld hFirst hSecond left right protect t full

private def siteBaseRelabel {k : ℕ} {H J : HistoryTree k} (h : H = J) :
    ReservedSkeletonRelabelV7 H.skeleton J.skeleton := by
  cases h
  exact RestorationSlope.identityRelabel H

private theorem siteBaseRelabel_spin {k : ℕ} {H J : HistoryTree k} (h : H = J) (i : Fin k) :
    (siteBaseRelabel h).spin i = i := by
  cases h
  rfl

theorem slopeIntegral_eq_on_same_base {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    {k : ℕ} (C E : ConnectedAppends D k) (left right : Fin k)
    (protect : Protection k) (t : ℝ) (full : Bool) (h : C.base = E.base) :
    C.integral (fun u v => term D A left right protect t full (C.summand u v)) =
      E.integral (fun u v => term D A left right protect t full (E.summand u v)) :=
  integral_eq_of_relabel dom g C E left right protect t full (siteBaseRelabel h) (siteBaseRelabel_spin h)

theorem slopePayoff_eq_term {D : Trial} {k : ℕ} (A : SourceChoices D) (C : ConnectedAppends D k)
    (left right : Fin k) (protect : Protection k) (full : Bool)
    (u : C.FirstChoice) (v : C.SecondChoice u) :
    slopePayoff A C left right protect full u v =
      RestorationSlopeExterior.term D A left right protect 1 full (C.summand u v) := by
  cases protect <;> cases full <;> rfl

theorem slopePayoffIntegral_eq_on_same_base {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    {k : ℕ} (C E : ConnectedAppends D k) (left right : Fin k)
    (protect : Protection k) (full : Bool) (h : C.base = E.base) :
    C.integral (slopePayoff A C left right protect full) =
      E.integral (slopePayoff A E left right protect full) := by
  have read (Z : ConnectedAppends D k) :
      slopePayoff A Z left right protect full =
        fun u v => RestorationSlopeExterior.term D A left right protect 1 full (Z.summand u v) :=
    funext fun u => funext fun v => slopePayoff_eq_term A Z left right protect full u v
  rw [read C,read E]
  exact slopeIntegral_eq_on_same_base dom g C E left right protect 1 full h

end SKUpper.Route.CubicSite
