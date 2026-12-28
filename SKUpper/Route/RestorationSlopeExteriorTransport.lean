module
public import SKUpper.Route.RestorationSlopeExteriorTerms
public import SKUpper.Route.RestorationSlopeTransport
public import SKUpper.Assemblies.VI.ReservedConnectedPaddingMarkedV15
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import all SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped BigOperators Classical

namespace SKUpper.Route.RestorationSlopeExterior

open Marked.NativeSchedule (AllGeometry)
open RestorationNative (Protection)
open RestorationSlope (skeleton_meets)
open private packetTerminalIntegral_relabel from
  SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

structure SupportedHistoryMatch {D : Trial} (A : SourceChoices D)
    {k l : ℕ} (H : HistoryTree k) (J : HistoryTree l) where
  ranks : ReservedMoveTransportV6 D H J
  inverse : ranks.HasRankInverseV13
  meets : ∀ i j, pairMeet H.original (i,j) = pairMeet J.original (ranks.name i,ranks.name j)
  next : ReservedWithinMoveAEV6 D H (fun v =>
    Nonempty (ReservedPaddingAppendMatchV14 ranks.name
      (v.apply (A k H)) ((ranks.move v).apply (A l J))))

def SupportedHistoryMatch.ofPadding {D : Trial} {A : SourceChoices D} (g : AllGeometry A)
    {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l} {e : Fin k ≃ Fin l}
    {U : AddressedAppend H} {V : AddressedAppend J} (M : ReservedPaddingAppendMatchV14 e U V) :
    SupportedHistoryMatch A U.after V.after :=
  ⟨(M.nextV14 D).moves,M.hasRankInverseV15,(M.nextV14 D).meets,
    M.ae_nextV14 (A U.arity U.after) (A V.arity V.after) (g _ _) (g _ _)
      (Nat.zero_lt_of_lt U.first.isLt) (Nat.zero_lt_of_lt V.first.isLt)⟩

def SupportedHistoryMatch.ofRelabel {D : Trial} {A : SourceChoices D} (g : AllGeometry A)
    {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (positive : 0 < k) :
    SupportedHistoryMatch A H J := by
  refine ⟨R.moveTransport,R.hasRankInverseV13,skeleton_meets R,?_⟩
  apply (reservedWithinMove_ae_legalV9 D H positive).mono
  intro v hv
  let W := reservedCanonicalMoveRelabelV9 R (A k H) (A l J) (g _ _) (g _ _) v hv
  exact ⟨.matched ⟨W.geometry,W.keepSpin,W.first,W.second⟩⟩

private theorem splitValue_eq {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {X Y : SplitRawTreeTest D} (e : Fin X.arity ≃ Fin Y.arity)
    (meets : ∀ i j, pairMeet X.history.original (i,j) = pairMeet Y.history.original (e i,e j))
    (hs : ∀ σ, X.scalarTest (σ ∘ e) = Y.scalarTest σ)
    (hr : ∀ σ, X.restTest (σ ∘ e) = Y.restTest σ) (t : ℝ) : X.value t = Y.value t := by
  have eq (ζ : SourceParameters) (P : SourceTest D X.arity) (Q : SourceTest D Y.arity)
      (h : ∀ σ, P (σ ∘ e) = Q σ) :
      originalTestValue D ζ X.history.original P = originalTestValue D ζ Y.history.original Q :=
    packetTerminalIntegral_relabel _ ((Marked.physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 ζ)
      _ _ e meets P Q h
  exact congrArg₂ (· * ·) (eq _ _ _ hs) (eq _ _ _ hr)

private theorem insertedValue_eq_of_padding {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {X Y : SplitRawTreeTest D} {e : Fin X.arity ≃ Fin Y.arity}
    {U : AddressedAppend X.history} {V : AddressedAppend Y.history}
    (M : ReservedPaddingAppendMatchV14 e U V)
    (hs : ∀ σ, X.scalarTest (σ ∘ e) = Y.scalarTest σ)
    (hr : ∀ σ, X.restTest (σ ∘ e) = Y.restTest σ)
    (color : Fin 2) (full : Bool) (t : ℝ) :
    (X.insert U color full).value t = (Y.insert V color full).value t := by
  let N := M.nextV14 D
  let f := N.moves.name
  have hm := N.meets U.first U.second
  have hf₁ : f U.first = V.first := N.first
  have hf₂ : f U.second = V.second := N.second
  change pairMeet U.after.original (U.first,U.second) = pairMeet V.after.original (f U.first,f U.second) at hm
  rw [hf₁,hf₂] at hm
  have insertTest (P : SourceTest D X.arity) (Q : SourceTest D Y.arity)
      (he : ∀ σ, P (σ ∘ e) = Q σ) (F : Level → SourceSpin D → SourceSpin D → ℝ)
      (σ : Fin V.arity → SourceSpin D) :
      insertedTest U P F (σ ∘ f) = insertedTest V Q F σ := by
    have keep : (σ ∘ f) ∘ U.keep.spin = (σ ∘ V.keep.spin) ∘ e :=
      funext (fun i => congrArg σ (N.old i))
    change P ((σ ∘ f) ∘ U.keep.spin) * F (pairMeet U.after.original (U.first,U.second))
        (σ (f U.first)) (σ (f U.second)) =
      Q (σ ∘ V.keep.spin) * F (pairMeet V.after.original (V.first,V.second)) (σ V.first) (σ V.second)
    rw [keep,he,hm,hf₁,hf₂]
  exact splitValue_eq dom (X := X.insert U color full) (Y := Y.insert V color full)
    f N.meets (insertTest _ _ hs _) (insertTest _ _ hr _) t

private theorem evaluate_eq {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    {X Y : SplitRawTreeTest D} (R : SupportedHistoryMatch A X.history Y.history)
    (hs : ∀ σ, X.scalarTest (σ ∘ R.ranks.name) = Y.scalarTest σ)
    (hr : ∀ σ, X.restTest (σ ∘ R.ranks.name) = Y.restTest σ)
    (color : Fin 2) (full : Bool) (t : ℝ) :
    RestorationSlope.evaluate X (A X.arity X.history) color full t =
      RestorationSlope.evaluate Y (A Y.arity Y.history) color full t := by
  unfold RestorationSlope.evaluate
  rw [splitValue_eq dom R.ranks.name R.meets hs hr t,
    (splitIndependent_integrable_on_source dom (A X.arity X.history) (g _ _) color full t).2,
    (splitIndependent_integrable_on_source dom (A Y.arity Y.history) (g _ _) color full t).2]
  apply congrArg (· + _)
  apply R.ranks.within_eq_of_inverse_congrV13 R.inverse
  exact R.next.mono fun _ ⟨M⟩ => insertedValue_eq_of_padding dom M hs hr color full t

theorem term_eq_of_historyMatch {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    {k : ℕ} {H J : HistoryTree k} {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (R : SupportedHistoryMatch A X.history Y.history)
    (old : ∀ i, R.ranks.name (X.original i) = Y.original i)
    (first : (R.ranks.name X.first.1,R.ranks.name X.first.2) = Y.first)
    (second : (R.ranks.name X.second.1,R.ranks.name X.second.2) = Y.second)
    (left right : Fin k) (protect : Protection k) (t : ℝ) (full : Bool) :
    term D A left right protect t full X = term D A left right protect t full Y := by
  let e := R.ranks.name
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 dom.2.2
  let retime {n : ℕ} (G : OriginalTree n) : OriginalTree n :=
    { G with level := varianceMap D ∘ G.level
             schedule := ⟨scalar.monotone.comp_antitone G.schedule.1,
               by rw [Function.comp_apply,G.schedule.2.1,scalar.one],
               by rw [Function.comp_apply,G.schedule.2.2,scalar.zero]⟩ }
  have pairs (b : Fin 3) :
      (e (X.pair left right b).1,e (X.pair left right b).2) = Y.pair left right b := by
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
      (retime X.history.original) (retime Y.history.original) e
      (fun i j => congrArg (varianceMap D) (R.meets i j)) P Q ?_
    intro σ
    apply Finset.prod_congr rfl
    intro b _
    simp only [Function.comp_apply]
    rw [show e (X.pair left right b).1 = (Y.pair left right b).1 from congrArg Prod.fst (pairs b),
      show e (X.pair left right b).2 = (Y.pair left right b).2 from congrArg Prod.snd (pairs b)]
  have hc : scalarSourceCumulant D X left right = scalarSourceCumulant D Y left right := by
    simp only [scalarSourceCumulant,moment]
  have hfirst := R.meets X.first.1 X.first.2
  have hsecond := R.meets X.second.1 X.second.2
  rw [first] at hfirst
  rw [second] at hsecond
  have ha : e X.first.1 = Y.first.1 := congrArg Prod.fst first
  have hb : e X.first.2 = Y.first.2 := congrArg Prod.snd first
  have hc' : e X.second.1 = Y.second.1 := congrArg Prod.fst second
  have hd : e X.second.2 = Y.second.2 := congrArg Prod.snd second
  have hRest (σ : Fin Y.arity → SourceSpin D) :
      appendRestMoment X full (σ ∘ e) = appendRestMoment Y full σ := by
    change restoredDefect D full (pairMeet X.history.original X.first)
        (σ (e X.first.1)) (σ (e X.first.2)) *
      restoredDefect D full (pairMeet X.history.original X.second)
        (σ (e X.second.1)) (σ (e X.second.2)) = _
    rw [hfirst,hsecond,ha,hb,hc',hd]
    rfl
  unfold term
  rw [hc]
  apply congrArg (_ * ·)
  cases protect with
  | none =>
    simp only [factorSlope,RestorationSlope.splitJet_one_eq]
    exact congrArg (_ * ·) (evaluate_eq dom g (X := restFactor X full) (Y := restFactor Y full)
      R (fun _ => rfl) hRest 1 full t)
  | some u =>
    obtain ⟨q,i,j⟩ := u
    have clip (σ : Fin Y.arity → SourceSpin D) :
        (protectedFactor (D := D) X q i j full).restTest (σ ∘ e) =
          (protectedFactor (D := D) Y q i j full).restTest σ := by
      simp only [protectedFactor,Function.comp_apply,e,old]
    have prod (σ : Fin Y.arity → SourceSpin D) :
        (combinedFactor (D := D) X q i j full).restTest (σ ∘ e) =
          (combinedFactor (D := D) Y q i j full).restTest σ :=
      congrArg₂ (· * ·) (clip σ) (hRest σ)
    have mP := splitValue_eq dom (X := restFactor X full) (Y := restFactor Y full)
      e R.meets (fun _ => rfl) hRest t
    have mA := splitValue_eq dom (X := protectedFactor X q i j full) (Y := protectedFactor Y q i j full)
      e R.meets (fun _ => rfl) clip t
    have eP := evaluate_eq dom g (X := restFactor X full) (Y := restFactor Y full)
      R (fun _ => rfl) hRest 1 full t
    have eA := evaluate_eq dom g (X := protectedFactor X q i j full) (Y := protectedFactor Y q i j full)
      R (fun _ => rfl) clip 1 full t
    have eB := evaluate_eq dom g (X := combinedFactor X q i j full) (Y := combinedFactor Y q i j full)
      R (fun _ => rfl) prod 1 full t
    simp only [factorSlope,RestorationSlope.splitJet_one_eq,RestorationSlope.splitJet_two_eq,mP,mA,eP,eA,eB]

theorem packetValue_eq_of_relabel {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {A : SourceChoices D} (g : AllGeometry A)
    {k : ℕ} (C E : ConnectedAppends D k) (left right : Fin k)
    (protect : Protection k) (t : ℝ) (full paired : Bool)
    (R : ReservedSkeletonRelabelV7 C.base.skeleton E.base.skeleton) (names : ∀ i, R.spin i = i) :
    packetValue D A C left right protect t full paired = packetValue D A E left right protect t full paired := by
  unfold packetValue
  apply congrArg (sourcePrefactor D paired * ·)
  unfold ConnectedAppends.integral
  apply R.moveTransport.within_eq_of_inverse_congrV13 R.hasRankInverseV13
  apply (reservedWithinMove_ae_legalV9 D C.base (Nat.zero_lt_of_lt left.isLt)).mono
  intro u hu
  let u' := u.mapNamesV6 R.spin R.rankEquiv
  let U := reservedCanonicalMoveRelabelV9 R C.first E.first C.firstGeometry E.firstGeometry u hu
  change withinMoveIntegral (D := D) (u.apply C.first).after (fun v =>
      term D A left right protect t full (C.summand u v)) =
    withinMoveIntegral (D := D) (u'.apply E.first).after (fun v =>
      term D A left right protect t full (E.summand u' v))
  apply U.geometry.moveTransport.within_eq_of_inverse_congrV13 U.geometry.hasRankInverseV13
  apply (reservedWithinMove_ae_legalV9 D (u.apply C.first).after
    (Nat.zero_lt_of_lt (u.apply C.first).first.isLt)).mono
  intro v hv
  let v' := v.mapNamesV6 U.geometry.spin U.geometry.rankEquiv
  let V := reservedCanonicalMoveRelabelV9 U.geometry (C.second u) (E.second u')
    (C.secondGeometry u) (E.secondGeometry u') v hv
  let X := C.summand u v
  let Y := E.summand u' v'
  let S := SupportedHistoryMatch.ofRelabel g V.geometry (Nat.zero_lt_of_lt X.first.1.isLt)
  have hOld (i : Fin k) : S.ranks.name (X.original i) = Y.original i := by
    change V.geometry.spin ((v.apply (C.second u)).keep.spin ((u.apply C.first).keep.spin i)) = _
    rw [V.keepSpin,U.keepSpin,names]
    rfl
  have hFirst : (S.ranks.name X.first.1,S.ranks.name X.first.2) = Y.first :=
    Prod.ext ((V.keepSpin _).trans (congrArg (v'.apply (E.second u')).keep.spin U.first))
      ((V.keepSpin _).trans (congrArg (v'.apply (E.second u')).keep.spin U.second))
  have hSecond : (S.ranks.name X.second.1,S.ranks.name X.second.2) = Y.second :=
    Prod.ext V.first V.second
  exact term_eq_of_historyMatch dom g S hOld hFirst hSecond left right protect t full

end SKUpper.Route.RestorationSlopeExterior
