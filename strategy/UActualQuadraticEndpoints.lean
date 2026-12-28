module
public import UActualQuadraticSections
public import SKUpper.Route.RestorationNativeConsumer
import all SKUpper.Assemblies.III.RouteTaylorPolarizedJets
import all SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import all SKUpper.Route.RestorationNativeConsumer
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import all SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import all SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
import all SKUpper.Route.ScheduledSignedOuterSections
import all SKUpper.Route.ScheduledSignedSections
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set FourPapersCommon QuantitativePaper SKUpper SKUpper.Route SKUpper.Marked
open scoped Classical

namespace SKSharp.ActualRestoration
noncomputable section

open Marked.NativeSchedule
open PrivateForkGeometry (withinMoveSectionTestsV6 withinMoveRankedIntegrableV6_of_bounded_sections)
open SKUpper.Route.RestorationNative (term)
open private within_integral_sub from SKUpper.Assemblies.III.RouteTaylorPolarizedJets
open private abs_withinMoveIntegral PairedSiteWithinMoveAEV6.mono
  from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
open private RestorationNative.singleIntegral_eq from SKUpper.Route.RestorationNativeConsumer
open private ForkSummandRelabel ForkSummandRelabel.pair ForkSummandRelabel.physical_eq from
  SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
open private packetTerminalIntegral_relabel from SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
open private sourcePrefactor_bound from SKUpper.Assemblies.III.SingleForkRawParityV4
open private joinedAppend measurable_rowScalar measurable_rowPhysical
  from SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
open private measurable_signedInner_slot signedInner from SKUpper.Route.ScheduledSignedOuterSections
open private rankedSections_of_borel from SKUpper.Route.ScheduledSignedSections

set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false

private theorem singleTerm_relabel
    {D : Trial} (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {H J : HistoryTree 2} {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (R : ForkSummandRelabel X Y) (t : ℝ) : term D 0 1 none t X = term D 0 1 none t Y := by
  have scalar := actualPrivateForkScalarRow D clock mass
  let retime {k : ℕ} (G : OriginalTree k) : OriginalTree k :=
    { G with level := varianceMap D ∘ G.level
             schedule := ⟨scalar.monotone.comp_antitone G.schedule.1,
               by rw [Function.comp_apply,G.schedule.2.1,scalar.one],
               by rw [Function.comp_apply,G.schedule.2.2,scalar.zero]⟩ }
  have pairs (b : Fin 3) :
      (R.spin (X.pair 0 1 b).1,R.spin (X.pair 0 1 b).2) = Y.pair 0 1 b := by
    fin_cases b
    · exact Prod.ext (R.original 0) (R.original 1)
    · exact R.first
    · exact R.second
  have scalarMoment (B : Finset (Fin 3)) : scalarPairMoment D X 0 1 B = scalarPairMoment D Y 0 1 B := by
    let P (σ : Fin X.arity → Configuration 1) :=
      ∏ b ∈ B, Paper.spinSign (σ (X.pair 0 1 b).1 0) * Paper.spinSign (σ (X.pair 0 1 b).2 0)
    let Q (σ : Fin Y.arity → Configuration 1) :=
      ∏ b ∈ B, Paper.spinSign (σ (Y.pair 0 1 b).1 0) * Paper.spinSign (σ (Y.pair 0 1 b).2 0)
    refine packetTerminalIntegral_relabel _ scalar.admissible
      (retime X.history.original) (retime Y.history.original) R.spin
      (fun i j => congrArg (varianceMap D) (R.meets i j)) P Q ?_
    intro σ
    apply Finset.prod_congr rfl
    intro b _
    simp only [Function.comp_apply]
    rw [show R.spin (X.pair 0 1 b).1 = (Y.pair 0 1 b).1 from congrArg Prod.fst (pairs b),
      show R.spin (X.pair 0 1 b).2 = (Y.pair 0 1 b).2 from congrArg Prod.snd (pairs b)]
  have sc : scalarSourceCumulant D X 0 1 = scalarSourceCumulant D Y 0 1 := by
    simp only [scalarSourceCumulant,scalarMoment]
  have hfirst := R.meets X.first.1 X.first.2
  have hsecond := R.meets X.second.1 X.second.2
  rw [R.first] at hfirst
  rw [R.second] at hsecond
  have ha : R.spin X.first.1 = Y.first.1 := congrArg Prod.fst R.first
  have hb : R.spin X.first.2 = Y.first.2 := congrArg Prod.snd R.first
  have hc : R.spin X.second.1 = Y.second.1 := congrArg Prod.fst R.second
  have hd : R.spin X.second.2 = Y.second.2 := congrArg Prod.snd R.second
  have hpay (σ : Fin Y.arity → SourceSpin D) :
      appendRestMoment X false (σ ∘ R.spin) = appendRestMoment Y false σ := by
    change restoredDefect D false (pairMeet X.history.original X.first)
        (σ (R.spin X.first.1)) (σ (R.spin X.first.2)) *
      restoredDefect D false (pairMeet X.history.original X.second)
        (σ (R.spin X.second.1)) (σ (R.spin X.second.2)) = _
    rw [hfirst, hsecond, ha, hb, hc, hd]
    rfl
  have hrow := (rows_of_clockGeometry D clock).1 (sourceFace 0 t)
  change scalarSourceCumulant D X 0 1 *
      originalTestValue D (sourceFace 0 t) X.history.original (appendRestMoment X false) =
    scalarSourceCumulant D Y 0 1 *
      originalTestValue D (sourceFace 0 t) Y.history.original (appendRestMoment Y false)
  rw [sc]
  exact congrArg (_ * ·) (packetTerminalIntegral_relabel _ hrow X.history.original
    Y.history.original R.spin R.meets _ _ hpay)

theorem actualSingleQuadratic_agrees {D : Trial}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) {p : Level} (hp : p ∈ physicalInterior)
    (A B : singleForkAppendsChoice D p) (t : ℝ) :
    oneOriginalSelectedQuadratic A.val t = oneOriginalSelectedQuadratic B.val t :=
  congrArg (sourcePrefactor D false * ·) (RestorationNative.singleIntegral_eq hp A B
    (term D 0 1 none t) (fun R => singleTerm_relabel clock mass R t))

theorem actualSingleQuadratic_eq_active {D : Trial}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) {p q : Level} (hp : p ∈ physicalInterior)
    (A : singleForkAppendsChoice D p) (t : ℝ) :
    oneOriginalSelectedQuadratic A.val t = activeQuadratic D .oneOriginal p q t := by
  have available : Nonempty (singleForkAppendsChoice D p) := ⟨A⟩
  rw [activeQuadratic,dite_eq_left available]
  exact actualSingleQuadratic_agrees clock mass hp A (Classical.choice available) t

def singleForkSitePhysicalReadout {D : Trial} {choices : SourceChoices D} (g : Marked.NativeSchedule.AllGeometry choices) :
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

theorem measurable_actualSingleForkSitePhysicalReadout {D : Trial}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) {choices : SourceChoices D} (g : Marked.NativeSchedule.AllGeometry choices)
    (J : Marked.NativeSchedule.RowIndex choices singleForkFamily) :
    Measurable (J.unweightedPayoff g (singleForkSitePhysicalReadout g)) := by
  have scalar := actualPrivateForkScalarRow D clock mass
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

private theorem actualSingleForkSitePhysicalReadout_abs_le {D : Trial}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) {choices : SourceChoices D} (g : Marked.NativeSchedule.AllGeometry choices)
    (x : SingleForkExterior) (u : _) (v : _) :
    |singleForkSitePhysicalReadout g x u v| ≤ 24 := by
  let X := (singleForkScheduledChoice choices g x).val.summand u v
  have hs := actualScalarCumulant_abs_le_six clock mass X 0 1
  have hp := Marked.physicalSourceMoment_one_abs_le_four D X 0 1
  change |scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1)| ≤ 24
  rw [abs_mul]
  exact (mul_le_mul hs hp (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem actualSingleForkSitePhysicalSections {D : Trial}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) {choices : SourceChoices D} (g : Marked.NativeSchedule.AllGeometry choices)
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
    measurable_actualSingleForkSitePhysicalReadout clock mass g J
  have hb (y : SingleForkExterior) (u : _) (v : _) : |singleForkSitePhysicalReadout g y u v| ≤ 24 :=
    actualSingleForkSitePhysicalReadout_abs_le clock mass g y u v
  constructor
  · intro u
    exact withinMoveRankedIntegrableV6_of_bounded_sections _ (by norm_num) (hb x u)
      (scheduledSignedFixedFirstSections_of_rawRows g singleForkFamily _ hm x u)
  · let inner := signedInner g singleForkFamily (singleForkSitePhysicalReadout g) x
    have hPair : Measurable (fun w : ℝ × ℝ => (x,w)) := measurable_const.prodMk measurable_id
    have hSlots (l : SKUpper.Route.MoveSlot A.base.vertices 2) : Measurable (fun w => inner (l.sample w)) := by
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

private theorem fullTerm_agrees {D : Trial}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) {H J : HistoryTree 2}
    {X : ConnectedSummand H} {Y : ConnectedSummand J} (M : ForkSummandRelabel X Y) :
    singleForkRawTestV4 (D := D) X = singleForkRawTestV4 (D := D) Y := by
  have scalar := actualPrivateForkScalarRow D clock mass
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

private theorem oneOriginalQuadratic_eq_on_scheduled {D : Trial}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) {p : Level} (hp : p ∈ physicalInterior)
    (A : singleForkAppendsChoice D p) :
    oneOriginalQuadratic D p = sourcePrefactor D false * A.val.integral
      (fun u v => singleForkRawTestV4 (D := D) (A.val.summand u v)) := by
  have existsPacket : Nonempty (singleForkAppendsChoice D p) := ⟨A⟩
  rw [oneOriginalQuadratic,dite_eq_left existsPacket]
  exact congrArg (sourcePrefactor D false * ·) (RestorationNative.singleIntegral_eq hp
    (Classical.choice existsPacket) A
    (fun X => singleForkRawTestV4 (D := D) X) (fun M => fullTerm_agrees clock mass M))

theorem actualSingleForkQuadraticEndpointCost
    {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {p q : Level} (hp : prescribedOriginal D p) :
    |activeQuadratic D .oneOriginal p q 1 - quadraticCorner D .oneOriginal p q| ≤
      (80000 * D.β^4) / (D.N : ℝ) := by
  obtain ⟨choices,hChoices⟩ := sourceRealization_at_time D clock.1.1
  let g : Marked.NativeSchedule.AllGeometry choices := fun k H =>
    (hChoices k H (Marked.NativeSchedule.history_arity_pos H)).1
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
    ActualRestoration.singleForkSections clock mass g x 1 (by simp)
  obtain ⟨hi,ho⟩ := actualSingleForkSitePhysicalSections clock mass g x
  have diff : A.integral (fun u v => f u v - h u v) = A.integral f - A.integral h := by
    unfold ConnectedAppends.integral
    rw [← within_integral_sub A.base sf.2 ho]
    apply congrArg (withinMoveIntegral (D := D) A.base)
    funext u
    exact within_integral_sub (u.apply A.first).after (sf.1 u) (hi u)
  have point := actualSingleForkSiteWeighted_cost hN clock mass hp packet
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
  have R := actualSingleQuadratic_eq_active clock mass (q := q) hp.1 packet 1
  rw [← R,quadraticCorner,oneOriginalQuadratic_eq_on_scheduled clock mass hp.1 packet]
  change |sourcePrefactor D false * A.integral f - sourcePrefactor D false * A.integral h| ≤ _
  rw [← mul_sub,abs_mul]
  refine (mul_le_mul (sourcePrefactor_bound D) pay (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = (9198 * D.β^4) / (D.N : ℝ) := by dsimp only [M]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [pow_nonneg D.positiveBeta.le 4]) (Nat.cast_nonneg _)

end
end SKSharp.ActualRestoration
