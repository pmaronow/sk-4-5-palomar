module
public import SKUpper.Assemblies.III.RouteSingleForkSiteSections
import all SKUpper.Assemblies.III.RouteTaylorPolarizedJets
import all SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import all SKUpper.Route.RestorationNativeConsumer
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import all SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open Marked.NativeSchedule
open PrivateForkGeometry (withinMoveSectionTestsV6)
open private within_integral_sub from SKUpper.Assemblies.III.RouteTaylorPolarizedJets
open private abs_withinMoveIntegral PairedSiteWithinMoveAEV6.mono
  from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
open private RestorationNative.singleIntegral_eq from SKUpper.Route.RestorationNativeConsumer
open private ForkSummandRelabel ForkSummandRelabel.pair ForkSummandRelabel.physical_eq from
  SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
open private packetTerminalIntegral_relabel from SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
open private sourcePrefactor_bound from SKUpper.Assemblies.III.SingleForkRawParityV4

private theorem fullTerm_agrees {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {H J : HistoryTree 2}
    {X : ConnectedSummand H} {Y : ConnectedSummand J} (M : ForkSummandRelabel X Y) :
    singleForkRawTestV4 (D := D) X = singleForkRawTestV4 (D := D) Y := by
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 dom.2.2
  let retime {k : ℕ} (G : OriginalTree k) : OriginalTree k :=
    {G with level := varianceMap D ∘ G.level
            schedule := ⟨scalar.monotone.comp_antitone G.schedule.1,
              by rw [Function.comp_apply,G.schedule.2.1,scalar.one],
              by rw [Function.comp_apply,G.schedule.2.2,scalar.zero]⟩}
  have mom (B : Finset (Fin 3)) : scalarPairMoment D X 0 1 B = scalarPairMoment D Y 0 1 B := by
    let P (σ : Fin X.arity → Configuration 1) :=
      ∏ b ∈ B, Paper.spinSign (σ (X.pair 0 1 b).1 0) * Paper.spinSign (σ (X.pair 0 1 b).2 0)
    let Q (σ : Fin Y.arity → Configuration 1) :=
      ∏ b ∈ B, Paper.spinSign (σ (Y.pair 0 1 b).1 0) * Paper.spinSign (σ (Y.pair 0 1 b).2 0)
    refine packetTerminalIntegral_relabel _ scalar.admissible (retime X.history.original)
      (retime Y.history.original) M.spin (fun i j => congrArg (varianceMap D) (M.meets i j)) P Q ?_
    intro σ
    apply Finset.prod_congr rfl
    intro b _
    simp only [Function.comp_apply]
    rw [show M.spin (X.pair 0 1 b).1 = (Y.pair 0 1 b).1 from congrArg Prod.fst (M.pair b),
        show M.spin (X.pair 0 1 b).2 = (Y.pair 0 1 b).2 from congrArg Prod.snd (M.pair b)]
  simp only [singleForkRawTestV4,scalarSourceCumulant,mom,(M.physical_eq D).1]

private theorem oneOriginalQuadratic_eq_on_scheduled {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {p : Level} (hp : p ∈ physicalInterior)
    (A : singleForkAppendsChoice D p) :
    oneOriginalQuadratic D p = sourcePrefactor D false * A.val.integral
      (fun u v => singleForkRawTestV4 (D := D) (A.val.summand u v)) := by
  have existsPacket : Nonempty (singleForkAppendsChoice D p) := ⟨A⟩
  rw [oneOriginalQuadratic,dite_eq_left existsPacket]
  exact congrArg (sourcePrefactor D false * ·) (RestorationNative.singleIntegral_eq hp
    (Classical.choice existsPacket) A
    (fun X => singleForkRawTestV4 (D := D) X) (fun M => fullTerm_agrees dom M))

theorem singleForkQuadraticEndpointCost
    (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {p q : Level} (hp : prescribedOriginal D p) :
    |activeQuadratic D .oneOriginal p q 1 - quadraticCorner D .oneOriginal p q| ≤
      (80000 * D.β^4) / (D.N : ℝ) := by
  let choices := selectedChoices K tag dom
  let g := selectedGeometry K tag dom
  let x : SingleForkExterior := ⟨p,hp.1⟩
  let packet := singleForkScheduledChoice choices g x
  let A := packet.val
  let f (u : A.FirstChoice) (v : A.SecondChoice u) :=
    RestorationNative.term D 0 1 none 1 (A.summand u v)
  let h := singleForkSitePhysicalReadout g x
  have sf : (∀ u : A.FirstChoice,
        RankedSourceIntegrable D (u.apply A.first).after.skeleton (withinMoveSectionTestsV6 (f u))) ∧
      RankedSourceIntegrable D A.base.skeleton (withinMoveSectionTestsV6 (fun u =>
        withinMoveIntegral (D := D) (u.apply A.first).after (f u))) :=
    RestorationNative.singleForkSections dom g x 1 (by simp)
  obtain ⟨hi,ho⟩ := singleForkSitePhysicalSections dom g x
  have diff : A.integral (fun u v => f u v - h u v) = A.integral f - A.integral h := by
    unfold ConnectedAppends.integral
    rw [← within_integral_sub A.base sf.2 ho]
    apply congrArg (withinMoveIntegral (D := D) A.base)
    funext u
    exact within_integral_sub (u.apply A.first).after (sf.1 u) (hi u)
  have point := singleForkSiteWeighted_cost contact slope dom hp packet
  let M := 48 / (D.N : ℝ)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have inner (u : A.FirstChoice)
      (hu : PairedSiteWithinMoveAEV6 D (u.apply A.first).after (fun v => |f u v - h u v| ≤ M)) :
      |withinMoveIntegral (D := D) (u.apply A.first).after (fun v => f u v - h u v)| ≤ 73*M := by
    let U := u.apply A.first
    have hn : (U.arity : ℝ) ≤ 4 := by exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
    have hC : 4*(U.arity : ℝ)^2 + 2*U.arity + 1 ≤ 73 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) U.arity) (sub_nonneg.mpr hn)]
    exact (abs_withinMoveIntegral U.after (Fin.pos U.first) _ M hM hu).trans
      (mul_le_mul_of_nonneg_right hC hM)
  have pay : |A.integral f - A.integral h| ≤ 1533*M := by
    rw [← diff]
    change |withinMoveIntegral (D := D) A.base
      (fun u => withinMoveIntegral (D := D) (u.apply A.first).after (fun v => f u v - h u v))| ≤ _
    have hp := abs_withinMoveIntegral A.base (by decide) _ (73*M) (by positivity) (point.mono inner)
    convert hp using 1
    ring
  have R := RestorationNative.singleQuadratic_eq_active dom (q := q) hp.1 packet 1
  rw [← R,quadraticCorner,oneOriginalQuadratic_eq_on_scheduled dom hp.1 packet]
  change |sourcePrefactor D false * A.integral f - sourcePrefactor D false * A.integral h| ≤ _
  rw [← mul_sub,abs_mul]
  refine (mul_le_mul (sourcePrefactor_bound D) pay (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = (9198 * D.β^4) / (D.N : ℝ) := by dsimp only [M]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [pow_nonneg D.positiveBeta.le 4]) (Nat.cast_nonneg _)

end SKUpper.Route
