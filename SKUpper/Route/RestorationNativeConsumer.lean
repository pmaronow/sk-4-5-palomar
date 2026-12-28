module
public import SKUpper.Route.RestorationNativeSections
public import SKUpper.Route.Marked.RestEndpointAgreement
public import SKUpper.Assemblies.III.RouteTaylorCubic
import SKUpper.Route.Marked.SourceHeatHandoff
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import SKUpper.Assemblies.VI.ReservedStrictClassNormalizationV15
import SKUpper.Assemblies.VI.ReservedConnectedPaddingGeometryV14
import all SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import all SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Topology BigOperators

namespace SKUpper.Route.RestorationNative
open Marked
open Marked.NativeSchedule (AllGeometry SingleForkExterior history_arity_pos
  selectedChoices selectedGeometry singleForkFamily)

open private ForkSummandRelabel forkBase_relabel forkIntegral_relabel from
  SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
open private packetTerminalIntegral_relabel packetRestTerm_relabel from
  SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
open private RestOnly ProbeRestFactorization probeRestFactorization_of_normalizationV3
  rawProtectedTest_rest rawProtectedTest_bound quadraticSplit quadraticJet
  quadraticJet_nil quadraticJet_eq_split sourceFace_derivative factor
  QuadraticSections connectedQuadratic_derivative from
  SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem singleTerm_relabel
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {H J : HistoryTree 2} {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (R : ForkSummandRelabel X Y) (t : ℝ) : term D 0 1 none t X = term D 0 1 none t Y := by
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance trialVarianceTransportV4 dom.2.2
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
  have hrow := (physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 (sourceFace 0 t)
  change scalarSourceCumulant D X 0 1 *
      originalTestValue D (sourceFace 0 t) X.history.original (appendRestMoment X false) =
    scalarSourceCumulant D Y 0 1 *
      originalTestValue D (sourceFace 0 t) Y.history.original (appendRestMoment Y false)
  rw [sc]
  exact congrArg (_ * ·) (packetTerminalIntegral_relabel _ hrow X.history.original
    Y.history.original R.spin R.meets _ _ hpay)

private theorem singleIntegral_eq {D : Trial} {p : Level} (hp : p ∈ physicalInterior)
    (A B : singleForkAppendsChoice D p)
    (F : {H : HistoryTree 2} → ConnectedSummand H → ℝ)
    (h : ∀ {H J : HistoryTree 2} {X : ConnectedSummand H} {Y : ConnectedSummand J},
      ForkSummandRelabel X Y → F X = F Y) :
    A.val.integral (fun u v => F (A.val.summand u v)) =
      B.val.integral (fun u v => F (B.val.summand u v)) := by
  have terminal := compensatedSourcePrunedRecordV3.2.1
  obtain ⟨R,names,marks⟩ := forkBase_relabel terminal hp.1 hp.2 A B
  exact forkIntegral_relabel A.val B.val terminal R names marks
    (A.property.2.2.trans B.property.2.2.symm) F F (fun _ _ M => h M)

theorem singleQuadratic_agrees {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {p : Level} (hp : p ∈ physicalInterior)
    (A B : singleForkAppendsChoice D p) (t : ℝ) :
    oneOriginalSelectedQuadratic A.val t = oneOriginalSelectedQuadratic B.val t :=
  congrArg (sourcePrefactor D false * ·) (singleIntegral_eq hp A B
    (term D 0 1 none t) (fun R => singleTerm_relabel dom R t))

theorem singleQuadratic_eq_active {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {p q : Level} (hp : p ∈ physicalInterior)
    (A : singleForkAppendsChoice D p) (t : ℝ) :
    oneOriginalSelectedQuadratic A.val t = activeQuadratic D .oneOriginal p q t := by
  have available : Nonempty (singleForkAppendsChoice D p) := ⟨A⟩
  rw [activeQuadratic,dite_eq_left available]
  exact singleQuadratic_agrees dom hp A (Classical.choice available) t

theorem singleQuadratic_measurable {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (t : ℝ) :
    Measurable (fun p : SingleForkExterior => activeQuadratic D .oneOriginal p.val p.val t) := by
  let choices := selectedChoices K tag dom
  let g : AllGeometry choices := selectedGeometry K tag dom
  have h := (integral_measurable (F := singleForkFamily) dom g 0 1 none t).const_mul
    (sourcePrefactor D false)
  convert h using 1
  funext p
  exact (singleQuadratic_eq_active dom p.property (singleForkScheduledChoice choices g p) t).symm

private theorem protectedIntegral_eq {D : Trial} {p q : Level} (originals : orderedOriginals D p q)
    (A B : protectedAppendsChoice D p q)
    (F : {H : HistoryTree 4} → ConnectedSummand H → ℝ)
    (h : ∀ {H J : HistoryTree 4} {X : ConnectedSummand H} {Y : ConnectedSummand J},
      ReservedConnectedSummandGeometryV14 X Y → F X = F Y) :
    A.val.integral (fun u v => F (A.val.summand u v)) =
      B.val.integral (fun u v => F (B.val.summand u v)) := by
  have hq := originals.2.1.1.1
  have hp := originals.1.1.2
  have agree {strict : Bool} {U V : ConnectedAppends D 4}
      (R : ReservedInvertibleClassTransportV14 D strict 0 U V) :
      U.integral (fun u v => F (U.summand u v)) =
        V.integral (fun u v => F (V.summand u v)) :=
    R.integral_eq F (fun S => h ⟨S.spin,S.original,S.first,S.second,S.meets⟩)
  rcases originals.2.2.eq_or_lt with rfl | sep
  · obtain ⟨R⟩ := reservedInvertibleTiedClassTransportV14 hq hp A B 0
    exact agree R
  · obtain ⟨span⟩ := reservedStrictClassTransportSpanV14_of_nativePaddingV15 D hq sep hp A B 0
    exact (agree span.fromReference).trans (agree span.fromPaired).symm

private def testCap (D : Trial) {k : ℕ} (protect : Protection k) : ℝ :=
  match protect with
  | none => 1
  | some (q,_,_) => 1 + (endpointWidth D.N + |clipMean D q|)

private theorem testCap_ge_one (D : Trial) {k : ℕ} (protect : Protection k) :
    1 ≤ testCap D protect := by
  cases protect with
  | none => exact le_rfl
  | some a =>
    obtain ⟨q,i,j⟩ := a
    apply le_add_of_nonneg_right
    unfold endpointWidth
    positivity

private theorem testBound {D : Trial} {k : ℕ} {H : HistoryTree k} (protect : Protection k)
    (X : ConnectedSummand H) (P : SourceTest D X.arity) (hP : probeTest D X protect = some P) :
    RestOnly P ∧ ∀ σ, |P σ| ≤ testCap D protect := by
  cases protect with
  | none => cases hP
  | some a =>
    obtain ⟨q,i,j⟩ := a
    have he : (fun σ => rawProtectedTest D q false (σ (X.original i)) (σ (X.original j))) = P :=
      Option.some.inj hP
    rw [← he]
    exact ⟨rawProtectedTest_rest _ _ _, fun σ => (rawProtectedTest_bound D q _ _).trans
      (by simp only [testCap]; linarith)⟩

private def restoredSlopeTerm {D : Trial} (A : SourceChoices D) {k : ℕ} {H : HistoryTree k}
    (l r : Fin k) (protect : Protection k) (X : ConnectedSummand H) : ℝ :=
  scalarSourceCumulant D X l r * quadraticSplit A X (probeTest D X protect)

private theorem termDerivative (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A) (fact : ProbeRestFactorization D)
    {k : ℕ} {H : HistoryTree k} (l r : Fin k) (protect : Protection k) (X : ConnectedSummand H) :
    HasDerivWithinAt (fun t => term D l r protect t X)
      (restoredSlopeTerm A l r protect X) (Icc 0 1) 0 := by
  have hX := Nat.zero_lt_of_lt (X.original l).isLt
  let f : SourceTest D X.arity := appendRestMoment X false
  have single (P : SourceTest D X.arity) :=
    sourceFace_derivative jets dom realized [factor X P]
      (by simpa only [List.mem_singleton,forall_eq] using hX)
      (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  have product (P Q : SourceTest D X.arity) :=
    sourceFace_derivative jets dom realized [factor X P,factor X Q]
      (by intro Z hZ; simp only [List.mem_cons,List.not_mem_nil,or_false] at hZ
          rcases hZ with rfl | rfl <;> exact hX)
      (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  have h : HasDerivWithinAt (fun t => quadraticJet A t [] X (probeTest D X protect))
      (quadraticJet A 0 [1] X (probeTest D X protect)) (Icc 0 1) 0 := by
    generalize probeTest D X protect = T
    cases T with
    | none => exact single f
    | some P => exact (single (fun σ => P σ * f σ)).sub (product P f)
  have hs := quadraticJet_eq_split rawNormalizationV4 dom fact A X (probeTest D X protect)
    (fun P hP => (testBound protect X P hP).1)
  rw [hs] at h
  simp only [quadraticJet_nil] at h
  exact h.const_mul (scalarSourceCumulant D X l r)

private theorem slopeTerm_eq (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A) (factor : ProbeRestFactorization D)
    {k : ℕ} {H J : HistoryTree k} (l r : Fin k) (protect : Protection k)
    {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (eq : ∀ t, term D l r protect t X = term D l r protect t Y) :
    restoredSlopeTerm A l r protect X = restoredSlopeTerm A l r protect Y := by
  have dx := termDerivative jets dom realized factor l r protect X
  have dy := termDerivative jets dom realized factor l r protect Y
  rw [show (fun t => term D l r protect t X) = (fun t => term D l r protect t Y) from funext eq] at dx
  have uniq := uniqueDiffOn_Icc_zero_one 0 (by norm_num)
  exact (dx.derivWithin uniq).symm.trans (dy.derivWithin uniq)

private theorem connectedDerivative (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A) (factor : ProbeRestFactorization D)
    {k : ℕ} (C : ConnectedAppends D k) (hk : 0 < k) (h4 : k ≤ 4)
    (left right : Fin k) (protect : Protection k) (paired : Bool)
    (sections : ActiveConnectedSectionsV3 C (fun t u v => term D left right protect t (C.summand u v))) :
    HasDerivWithinAt (fun t => connectedQuadraticWith D paired C left right
      (fun X => activeQuadraticRestMomentV3 X (probeTest D X protect) t))
      (sourcePrefactor D paired * C.integral (fun u v =>
        restoredSlopeTerm A left right protect (C.summand u v))) (Icc 0 1) 0 := by
  have bound (u : C.FirstChoice) (v : C.SecondChoice u) :
      ‖scalarSourceCumulant D (C.summand u v) left right‖ ≤ 6 := by
    rw [Real.norm_eq_abs]
    exact activeScalarCumulant_abs_le_sixV3 normalizedRowLawsV3.1 trialVarianceTransportV4
      dom _ left right
  have data : QuadraticSections C left right (fun X => probeTest D X protect) :=
    ⟨6,by norm_num,bound,sections⟩
  exact connectedQuadratic_derivative jets rawNormalizationV4 dom realized factor C hk h4 paired
    left right (fun X => probeTest D X protect) (testCap_ge_one D protect) (testBound protect) data

theorem activeQuadraticRestorationDerivative_of_native
    (jets : CompensatedSourceRepeatedSourceJetStatement) :
    ActiveQuadraticRestorationDerivativeStatement := by
  intro D K tag dom mark p q originals
  have availableSource : Nonempty (realizedChoices D) := by
    obtain ⟨source,realized,_⟩ := realizedRankFamilyV4 D K tag dom
    exact ⟨⟨source,realized⟩⟩
  let a := Classical.choice availableSource
  let g : AllGeometry a.val := fun k H => (a.property k H (history_arity_pos H)).1
  have fact : ProbeRestFactorization D := probeRestFactorization_of_normalizationV3 rawNormalizationV4 dom
  cases mark with
  | oneOriginal =>
    have hp : p ∈ physicalInterior := originals.1
    let packet := singleForkScheduledChoice a.val g ⟨p,hp⟩
    have available : Nonempty (singleForkAppendsChoice D p) := ⟨packet⟩
    have curve : activeQuadratic D .oneOriginal p q = oneOriginalSelectedQuadratic packet.val :=
      funext fun t => (singleQuadratic_eq_active dom hp packet t).symm
    have slope : quadraticRestorationSlope D .oneOriginal p q 0 false =
        sourcePrefactor D false * packet.val.integral (fun u v =>
          restoredSlopeTerm a.val 0 1 none (packet.val.summand u v)) := by
      simp only [quadraticRestorationSlope, chooseSourceValue, dite_eq_left availableSource,
        dite_eq_left available]
      exact congrArg (sourcePrefactor D false * ·)
        (singleIntegral_eq hp (Classical.choice available) packet
          (restoredSlopeTerm a.val 0 1 none)
          (fun R => slopeTerm_eq jets dom a.property fact 0 1 none (singleTerm_relabel dom R)))
    rw [curve,slope]
    exact connectedDerivative jets dom a.property fact packet.val (by decide) (by decide)
      0 1 none false (singleForkSections dom g ⟨p,hp⟩)
  | protectedPair =>
    change orderedOriginals D p q at originals
    let packet := scheduledProtectedEndpointPacket g originals
    have available : Nonempty (protectedAppendsChoice D p q) := ⟨packet⟩
    have curve : activeQuadratic D .protectedPair p q = protectedPacketRestQuadraticV5 D q packet.val :=
      funext fun t => (RestEndpoint.restQuadratic_eq_active dom.2.2 originals packet t).symm
    let test : Protection 4 := some (q,2,3)
    have slope : quadraticRestorationSlope D .protectedPair p q 0 false =
        sourcePrefactor D true * packet.val.integral (fun u v =>
          restoredSlopeTerm a.val 0 1 test (packet.val.summand u v)) := by
      simp only [quadraticRestorationSlope, chooseSourceValue, dite_eq_left availableSource,
        dite_eq_left available]
      exact congrArg (sourcePrefactor D true * ·)
        (protectedIntegral_eq originals (Classical.choice available) packet
          (restoredSlopeTerm a.val 0 1 test) (fun R =>
            slopeTerm_eq jets dom a.property fact 0 1 test (fun t => packetRestTerm_relabel dom q t R)))
    rw [curve,slope]
    exact connectedDerivative jets dom a.property fact packet.val (by decide) (by decide)
      0 1 test true (protectedSections dom g originals)

theorem activeQuadraticRestorationDerivative : ActiveQuadraticRestorationDerivativeStatement :=
  activeQuadraticRestorationDerivative_of_native MarkedHeat.repeatedSourceJet

end SKUpper.Route.RestorationNative
