module
public import SKUpper.Route.QuadraticPhaseSchedule
import all SKUpper.Route.QuadraticPhaseSchedule
import all SKUpper.Route.ThermalPhaseSchedule
import all SKUpper.Joint.ExceptionalReuseAgreementV6
import all SKUpper.MarkedAdapters.PhysicalReuseTransportV2
import all SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
import all SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import all SKUpper.Assemblies.III.PairedReservedFreshV6
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKUpper.Route.SignedReusePhaseSchedule

open ThermalPhaseSchedule (phaseFamily phaseAppends connected selection selection_appends)
open Marked.NativeSchedule (AllGeometry scheduledRows)

open private protectedStrictReuse_toBare tiedReuseTransport ReuseTransport.firstCrossing_eq
  ReuseTransport.secondCrossing_eq ReuseTransport.offStripRaw_eq ReuseTransport.offStripCollapsed_eq
  ReuseTransport.offStripMatched_eq from SKUpper.Joint.ExceptionalReuseAgreementV6
open private ThermalPhaseSchedule.moved ThermalPhaseSchedule.earlier ThermalPhaseSchedule.times
  ThermalPhaseSchedule.originalTree ThermalPhaseSchedule.oldLabels ThermalPhaseSchedule.firstPair
  ThermalPhaseSchedule.secondPair ThermalPhaseSchedule.measurable_time
  ThermalPhaseSchedule.measurable_earlier ThermalPhaseSchedule.physical_on_template
  ThermalPhaseSchedule.scalar_on_template ThermalPhaseSchedule.section_five_pos
  from SKUpper.Route.ThermalPhaseSchedule
open private QuadraticPhaseSchedule.wholeParts_eq_raw QuadraticPhaseSchedule.raw_abs_le
  from SKUpper.Route.QuadraticPhaseSchedule
open private ProtectedReuseChoiceV2.wholeParts from SKUpper.Assemblies.III.PairedSignedPartition
open private Marked.collapsedSpinTest Marked.spinRead from SKUpper.MarkedAdapters.PhysicalReuseTransportV2
open private jointCenteredPairClip_measurableV6 expectedSelfOverlap_measurableV6
  from SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
open private centeredPairClip_abs_leV4 realIntegral_abs_le_of_prob
  from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
open private ReservedClassSeven.scalarSourceCumulant_abs_six from SKUpper.Assemblies.III.PairedReservedFreshV6
open private reservedSourceWeightBound from SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
open private transportHistory_originCode originCode joinSummand
  from SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem phase_eq_of_selection {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (A B : ProtectedReuseSelectionV2 D)
    (strict : Bool) (c : Fin 4) :
    pairedReusePhaseValueV5 A strict c = pairedReusePhaseValueV5 B strict c := by
  funext z
  by_cases hz : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1
  · let a := A z.1 z.2 hz.1 hz.2.1 hz.2.2
    let b := B z.1 z.2 hz.1 hz.2.1 hz.2.2
    cases strict
    · obtain ⟨R⟩ := tiedReuseTransport hz.1 (hz.2.1.trans hz.2.2) a.tied b.tied
      fin_cases c
      · simpa [pairedReusePhaseValueV5, protectedReuseOnV2, hz, a, b] using
          ReuseTransport.firstCrossing_eq R domain z.1 z.2
      · simpa [pairedReusePhaseValueV5, protectedReuseOnV2, hz, a, b] using
          ReuseTransport.secondCrossing_eq R domain z.1 z.2
      · simpa [pairedReusePhaseValueV5, protectedReuseOnV2, hz, a, b] using
          ReuseTransport.offStripRaw_eq R domain z.1 z.2
      · simp [pairedReusePhaseValueV5, protectedReuseOnV2, hz]
    · obtain ⟨R⟩ := protectedStrictReuse_toBare hz.1 hz.2.1 hz.2.2 a.strict
      obtain ⟨S⟩ := protectedStrictReuse_toBare hz.1 hz.2.1 hz.2.2 b.strict
      fin_cases c
      · simpa [pairedReusePhaseValueV5, protectedReuseOnV2, hz, a, b] using
          (ReuseTransport.firstCrossing_eq R domain z.1 z.2).trans
            (ReuseTransport.firstCrossing_eq S domain z.1 z.2).symm
      · simpa [pairedReusePhaseValueV5, protectedReuseOnV2, hz, a, b] using
          (ReuseTransport.secondCrossing_eq R domain z.1 z.2).trans
            (ReuseTransport.secondCrossing_eq S domain z.1 z.2).symm
      · simpa [pairedReusePhaseValueV5, protectedReuseOnV2, hz, a, b] using
          (ReuseTransport.offStripCollapsed_eq R domain z.2 hz.2.2).trans
            (ReuseTransport.offStripCollapsed_eq S domain z.2 hz.2.2).symm
      · simpa [pairedReusePhaseValueV5, protectedReuseOnV2, hz, a, b] using
          (ReuseTransport.offStripMatched_eq R domain z.2 hz.2.2).trans
            (ReuseTransport.offStripMatched_eq S domain z.2 hz.2.2).symm
  · simp [pairedReusePhaseValueV5, protectedReuseOnV2, hz]

def timeChange (retime : Bool) (p q r : Level) : Level :=
  if retime then retimeExterior p q r else r

def spinTripleOnSchedule (D : Trial) {d k : ℕ} (T : FiniteTerminalGenealogy d)
    (labels : Fin k ≃ SpinAddress T) (time : ℕ → Level) (q : Level)
    (original : Fin 4 → Fin k) (first second : Fin k × Fin k) (test : ℝ → ℝ) : ℝ :=
  ∫ y : Marked.RawSample D.N T,
        let σ := fun i => spinAt (E := VectorBrownianSample D.N) (S := Configuration D.N) (labels i) y.2
        let raw := fun ab : Fin k × Fin k => overlap D.N (σ ab.1) (σ ab.2) -
          expectedSelfOverlap D (time (observationCommonLevel T (labels ab.1) (labels ab.2)))
        test (centeredPairClip D q (σ (original 2)) (σ (original 3)) * raw first * raw second)
    ∂rawLaw (physicalRow D) time T

set_option backward.isDefEq.respectTransparency true in
private theorem spinTripleOnSchedule_measurable {I : Type} [MeasurableSpace I]
    (D : Trial) (hρ : 0 < D.ρ) {d k : ℕ} (T : FiniteTerminalGenealogy d)
    (labels : Fin k ≃ SpinAddress T) (time : I → ℕ → Level)
    (ht : ∀ i, Measurable (fun z => time z i))
    (valid : ∀ z, Antitone (time z) ∧ time z 0 = 1 ∧ time z d = 0)
    (q : I → Level) (hq : Measurable q) (original : Fin 4 → Fin k)
    (first second : Fin k × Fin k) (test : ℝ → ℝ) (htest : Measurable test) :
    Measurable (fun z => spinTripleOnSchedule D T labels (time z) (q z) original first second test) := by
  let Ω := I × ObservedTreeSample D.N k 0
  let spin (u : Ω) (i : Fin k) := u.2.2.1 i
  have hs (i : Fin k) : Measurable (fun u => spin u i) :=
    (measurable_pi_apply i).comp measurable_snd.snd.fst
  have hq' : Measurable (fun u : Ω => q u.1) := hq.comp measurable_fst
  have clip : Measurable (fun u : Ω => centeredPairClip D (q u.1)
      (spin u (original 2)) (spin u (original 3))) := by
    simpa only [Function.comp_def] using (jointCenteredPairClip_measurableV6 D hρ).comp
      (hq'.prodMk ((hs (original 2)).prodMk (hs (original 3))))
  let part (ab : Fin k × Fin k) (u : Ω) :=
    overlap D.N (spin u ab.1) (spin u ab.2) - expectedSelfOverlap D
      (time u.1 (observationCommonLevel T (labels ab.1) (labels ab.2)))
  have hp (ab : Fin k × Fin k) : Measurable (part ab) := by
    let j := observationCommonLevel T (labels ab.1) (labels ab.2)
    have hLevel : Measurable (fun u : Ω => time u.1 j) := (ht j).comp measurable_fst
    have hOverlap : Measurable (fun u : Ω => overlap D.N (spin u ab.1) (spin u ab.2)) :=
      (measurable_of_finite (fun s : Configuration D.N × Configuration D.N => overlap D.N s.1 s.2)).comp
        ((hs ab.1).prodMk (hs ab.2))
    exact hOverlap.sub ((expectedSelfOverlap_measurableV6 D).comp hLevel)
  let f (u : Ω) := test (centeredPairClip D (q u.1) (spin u (original 2)) (spin u (original 3)) *
    part first u * part second u)
  have hf : Measurable f := htest.comp ((clip.mul (hp first)).mul (hp second))
  let path : Fin 0 → Fin k := Fin.elim0
  let mark (_ : I) : Fin 0 → Level := Fin.elim0
  have hObs := measurable_observedTreeIntegralOnScheduleV5 (physicalRow D)
    (physicalSourceRow_admissible D) Marked.normalizedRowLawsV3.1 T labels time ht valid
    path mark (fun i => (i.elim0 : Measurable (fun z => mark z i))) f hf
  convert hObs using 1
  funext z
  let read (y : Marked.RawSample D.N T) : ObservedTreeSample D.N k 0 :=
    (y.1, (fun i => spinAt (E := VectorBrownianSample D.N) (S := Configuration D.N) (labels i) y.2),
      fun i => fieldAlong (physicalRow D) (time z) T (labels (path i)) 0 y.2 (mark z i))
  have hRead : Measurable read :=
    measurable_fst.prodMk ((Measurable.of_eval fun i =>
      (measurable_observationLeafSpin T (labels i)).comp measurable_snd).prodMk
      (Measurable.of_eval fun i => i.elim0))
  change (∫ y, f (z,read y) ∂rawLaw (physicalRow D) (time z) T) =
    ∫ y, f (z,y) ∂(rawLaw (physicalRow D) (time z) T).map read
  exact (integral_map hRead.aemeasurable (hf.comp measurable_prodMk_left).aestronglyMeasurable).symm

def nativeSpinTriple (D : Trial) (p q : Level) (retime : Bool) (test : ℝ → ℝ)
    {H : HistoryTree 4} (X : ConnectedSummand H) : ℝ :=
  let G := X.history.original
  spinTripleOnSchedule D G.tree G.labels (timeChange retime p q ∘ G.level) q
    X.original X.first X.second test

private abbrev retimedMoment (D : Trial) (p q : Level) {H : HistoryTree 4}
    (X : ConnectedSummand H) : ℝ := nativeSpinTriple D p q true id X

theorem nativeSpinTriple_false_abs_eq_fusionRawTripleNorm (D : Trial) (p q : Level)
    (A : ConnectedAppends D 4) (u : A.FirstChoice) (v : A.SecondChoice u) :
    nativeSpinTriple D p q false abs (A.summand u v) = fusionRawTripleNorm D q A u v := by
  let X := A.summand u v
  let G := X.history.original
  let R := physicalRow D
  let path : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original 2 else if i = 1 then X.first.1 else X.second.1
  let stamp : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet G (X.original 2, X.original 3)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let read : Marked.RawSample D.N G.tree → ObservedTreeSample D.N X.arity 3 := fun y =>
    (y.1, Marked.spinRead D.N G y,
      fun j => fieldAlong R G.level G.tree (G.labels (path j)) 0 y.2 (stamp j))
  have hread : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk (Measurable.of_eval fun j => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (path j)) (stamp j)).comp
        (measurable_const.prodMk measurable_snd)
  let test (σ : Fin X.arity → Configuration D.N) := |protectedValue q X σ *
    physicalRawPair D G X.first σ * physicalRawPair D G X.second σ|
  have htest : Measurable (fun z : ObservedTreeSample D.N X.arity 3 => test z.2.1) :=
    (measurable_of_finite test).comp measurable_snd.fst
  change (∫ y, test (Marked.spinRead D.N G y) ∂rawLaw R G.level G.tree) =
    ∫ z : ObservedTreeSample D.N X.arity 3, test z.2.1 ∂(rawLaw R G.level G.tree).map read
  exact (integral_map hread.aemeasurable htest.aestronglyMeasurable).symm

private theorem retimedMoment_abs_le (D : Trial) (p q : Level) (hp : p < 1) {H : HistoryTree 4}
    (X : ConnectedSummand H) : |retimedMoment D p q X| ≤ 8 := by
  let G := Marked.retimedOriginalV2 p q hp X.history.original
  let _ : IsProbabilityMeasure (rawLaw (physicalRow D) G.level G.tree) :=
    (Marked.normalizedRowLawsV3.1 D.N (physicalRow D) (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  change |∫ y, Marked.collapsedSpinTest D p q X (Marked.spinRead D.N X.history.original y)
    ∂rawLaw (physicalRow D) G.level G.tree| ≤ 8
  apply realIntegral_abs_le_of_prob
  intro y
  let σ := Marked.spinRead D.N X.history.original y
  let part (ab : Fin X.arity × Fin X.arity) := overlap D.N (σ ab.1) (σ ab.2) -
    expectedSelfOverlap D (retimeExterior p q (pairMeet X.history.original ab))
  have hpart (ab : Fin X.arity × Fin X.arity) : |part ab| ≤ 2 := by
    have hmean := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) (retimeExterior p q (pairMeet X.history.original ab))
    change expectedSelfOverlap D (retimeExterior p q (pairMeet X.history.original ab)) ∈ Icc (0 : ℝ) 1 at hmean
    unfold part
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hmean.1]
    linarith [Marked.comparison_abs_overlap_le (σ ab.1) (σ ab.2), hmean.2]
  change |protectedValue q X σ * part X.first * part X.second| ≤ 8
  simp only [abs_mul]
  exact (mul_le_mul (mul_le_mul (centeredPairClip_abs_leV4 D q _ _) (hpart X.first)
    (abs_nonneg _) (by norm_num)) (hpart X.second) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem measurable_retime {I : Type} [MeasurableSpace I] {p q r : I → Level}
    (hp : Measurable p) (hq : Measurable q) (hr : Measurable r) :
    Measurable (fun i => retimeExterior (p i) (q i) (r i)) := by
  have h₁ : MeasurableSet {i | q i ≤ r i} :=
    measurableSet_le hq hr
  have h₂ : MeasurableSet {i | r i ≤ p i} :=
    measurableSet_le hr hp
  change Measurable (fun i => if i ∈ {j | q j ≤ r j} ∩ {j | r j ≤ p j} then q i else r i)
  exact Measurable.ite (h₁.inter h₂) hq hr

private theorem isCrossing_append (D : Trial) (p q : Level) (a b : List ℝ) :
    isCrossing D p q (a ++ b) ↔ isCrossing D p q a ∨ isCrossing D p q b := by
  simp only [isCrossing, List.mem_append, or_and_right, exists_or]

theorem crossing_slot_measurable {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (s : MoveSlot v k) {p q : I → Level} {w : I → ℝ × ℝ}
    (hp : Measurable p) (hq : Measurable q) (hw : Measurable w) :
    MeasurableSet {x | isCrossing D (p x) (q x) (s.sample (w x)).creationRanks} := by
  have single (r : I → ℝ) (hr : Measurable r) :
      MeasurableSet {x | isCrossing D (p x) (q x) [r x]} := by
    have hquant : Measurable (fun x => freeQuantile D (r x)) :=
      (parisiFreeQuantile_measurable D.profile.val D.s).comp hr
    have h₁ : MeasurableSet {x | q x ≤ freeQuantile D (r x)} := measurableSet_le hq hquant
    have h₂ : MeasurableSet {x | freeQuantile D (r x) ≤ p x} := measurableSet_le hquant hp
    convert h₁.inter h₂ using 1
    ext x
    simp [isCrossing]
  have address (a : AddressSlot v) (r : I → ℝ) (hr : Measurable r) :
      MeasurableSet {x | isCrossing D (p x) (q x) (choiceRanks (a.sample (r x)))} := by
    cases a
    · simp [AddressSlot.sample, choiceRanks, isCrossing]
    · exact single r hr
  cases s with
  | oldPair => simp [MoveSlot.sample, WithinMove.creationRanks, isCrossing]
  | oldFresh _ a | same a => exact address a _ hw.fst
  | separate a b =>
    simpa only [MoveSlot.sample, WithinMove.creationRanks, isCrossing_append, ← Set.ofPred_or] using
      (address a _ hw.fst).union (address b _ hw.snd)
  | branch a =>
    simpa only [MoveSlot.sample, WithinMove.creationRanks, isCrossing_append, ← Set.ofPred_or] using
      (address a _ hw.fst).union (single _ hw.snd)

private def rankMask (D : Trial) (p q : Level) (c : Fin 4) (u v : List ℝ) : Prop :=
  if c = 0 then isCrossing D p q u
  else if c = 1 then ¬ isCrossing D p q u ∧ isCrossing D p q v
  else ¬ isCrossing D p q u ∧ ¬ isCrossing D p q v

def repeatMask {H : HistoryTree 4} (X : ConnectedSummand H) : Bool :=
  repeatedCreation (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)

private theorem repeated_originCode (a b : TestedOrigin) :
    repeatedCreation (originCode a) (originCode b) = repeatedCreation a b := by
  cases a <;> cases b <;> rfl

private def termMoment (D : Trial) (p q : Level) (strict : Bool) (c : Fin 4)
    {H : HistoryTree 4} (X : ConnectedSummand H) : ℝ :=
  let raw := physicalSourceMoment D X 2 3 (protectedValue q X)
  let collapsed := retimedMoment D p q X
  if c = 0 then raw else if c = 1 then raw
  else if c = 2 then (if strict then collapsed else raw)
  else if strict then collapsed - raw else 0

private def reuseTerm (D : Trial) (p q : Level) (strict : Bool) (c : Fin 4)
    {H : HistoryTree 4} (X : ConnectedSummand H) (u v : List ℝ) : ℝ :=
  if repeatMask X ∧ rankMask D p q c u v then
    scalarSourceCumulant D X 0 1 * termMoment D p q strict c X
  else 0

private def readout {D : Trial} (F : ScheduledAppends D ThermalPhaseSchedule.Exterior 4) (strict : Bool) (c : Fin 4) :
    ScheduledMoveRows.Readout F :=
  fun z u v => sourcePrefactor D true * reuseTerm D z.val.1 z.val.2 strict c
    ((connected F z).summand u v) u.creationRanks v.creationRanks

private theorem readout_of_append {D : Trial} {H : HistoryTree 4}
    (p q : Level) (strict : Bool) (c : Fin 4) (u v : List ℝ)
    {A A' : AddressedAppend H} {B : AddressedAppend A.after} {B' : AddressedAppend A'.after}
    (h₁ : A = A') (h₂ : HEq B B') :
    reuseTerm D p q strict c (joinSummand A B) u v =
      reuseTerm D p q strict c (joinSummand A' B') u v := by
  cases h₁
  cases eq_of_heq h₂
  rfl

private theorem transferSlot_ranks {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H}
    (e : A = B) (s : MoveSlot B.after.vertices B.arity) (w : ℝ × ℝ) :
    ((Marked.NativeSchedule.RowIndex.transferSlot e s).sample w).creationRanks = (s.sample w).creationRanks := by
  cases e
  rfl

section Rows

variable {D : Trial} {choices : SourceChoices D}
  {F : Marked.NativeSchedule.HistoryFamily ThermalPhaseSchedule.Exterior 4} (J : Marked.NativeSchedule.RowIndex choices F)

abbrev templateSummand (p : J.secondFiber) : ConnectedSummand (F.history p.val.1.val.1) :=
  let A := J.firstCell.append p.val.1
  let B := J.secondCell.append p
  ⟨B.arity, B.after, B.keep.spin ∘ A.keep.spin,
    (B.keep.spin A.first, B.keep.spin A.second), (B.first,B.second)⟩

private abbrev later (p : J.secondFiber) : Level := p.val.1.val.1.val.1

private theorem measurable_later : Measurable (later J) :=
  measurable_subtype_coe.fst.comp measurable_subtype_coe.fst.subtype_coe.fst

theorem measurable_nativeSpinTriple_on_template (hρ : 0 < D.ρ) (retime : Bool)
    (test : ℝ → ℝ) (htest : Measurable test) :
    Measurable (fun p : J.secondFiber => nativeSpinTriple D p.val.1.val.1.val.1
      p.val.1.val.1.val.2 retime test (templateSummand J p)) := by
  let G := ThermalPhaseSchedule.originalTree J
  let time (p : J.secondFiber) (i : ℕ) := timeChange retime (later J p)
    (ThermalPhaseSchedule.earlier J p) (ThermalPhaseSchedule.times J p i)
  have ht (i : ℕ) : Measurable (fun p => time p i) := by
    cases retime
    · exact ThermalPhaseSchedule.measurable_time J i
    · exact measurable_retime (measurable_later J) (ThermalPhaseSchedule.measurable_earlier J)
        (ThermalPhaseSchedule.measurable_time J i)
  have valid (p : J.secondFiber) : Antitone (time p) ∧ time p 0 = 1 ∧ time p G.depth = 0 := by
    let X := ThermalPhaseSchedule.moved J p
    cases retime
    · exact X.history.original.schedule
    · exact (Marked.retimedOriginalV2 (later J p) (ThermalPhaseSchedule.earlier J p)
        p.val.1.val.1.property.2.2 X.history.original).schedule
  have h := spinTripleOnSchedule_measurable D hρ G.tree G.labels time ht valid
    (ThermalPhaseSchedule.earlier J) (ThermalPhaseSchedule.measurable_earlier J)
    (ThermalPhaseSchedule.oldLabels J) (ThermalPhaseSchedule.firstPair J)
    (ThermalPhaseSchedule.secondPair J) test htest
  convert h using 1
  funext p
  rfl

private theorem retimed_on_template (hρ : 0 < D.ρ) :
    Measurable (fun p : J.secondFiber => retimedMoment D (later J p)
      (ThermalPhaseSchedule.earlier J p) (ThermalPhaseSchedule.moved J p)) :=
  measurable_nativeSpinTriple_on_template J hρ true id measurable_id

private theorem raw_on_template (hρ : 0 < D.ρ) :
    Measurable (fun p : J.secondFiber =>
      let X := ThermalPhaseSchedule.moved J p
      let q := ThermalPhaseSchedule.earlier J p
      physicalSourceMoment D X 2 3 (protectedValue q X)) := by
  simp_rw [← QuadraticPhaseSchedule.wholeParts_eq_raw, ProtectedReuseChoiceV2.wholeParts]
  have h (a b : OverlapPart) := ThermalPhaseSchedule.physical_on_template J hρ a b .whole
  exact ((h .prefix .prefix).add (h .prefix .thermal)).add ((h .thermal .prefix).add (h .thermal .thermal))

theorem repeat_on_template (p : J.secondFiber) :
    let A := J.firstCell.template
    let B := J.secondCell.template
    repeatMask (templateSummand J p) =
      repeatedCreation (B.after.testedOrigin (B.keep.spin A.first, B.keep.spin A.second))
        (B.after.testedOrigin (B.first, B.second)) := by
  unfold repeatMask
  let H := J.secondCell.template.after
  let e := J.secondCell.relevel p
  let r := J.secondCell.output.ranks p
  let a := ThermalPhaseSchedule.firstPair J
  let b := ThermalPhaseSchedule.secondPair J
  change repeatedCreation ((transportHistory H e r).testedOrigin a)
    ((transportHistory H e r).testedOrigin b) = _
  rw [← repeated_originCode, transportHistory_originCode, transportHistory_originCode, repeated_originCode]

theorem secondRanks_flatten (g : AllGeometry choices) (p : J.secondFiber)
    (h : J.left.canonical p.val.1.val.2 = p.val.1.val.2) :
    ((J.row g).secondMove p.val.1.val.1 p.val.1.val.2 p.val.2).creationRanks =
      (J.right.sample p.val.2).creationRanks := by
  have hguard : J.firstGuard p.val.1.val := ⟨p.val.1.property,h⟩
  change ((J.secondSlot g p.val.1.val.1 p.val.1.val.2).sample p.val.2).creationRanks = _
  rw [Marked.NativeSchedule.RowIndex.secondSlot, dite_eq_left hguard]
  exact transferSlot_ranks (J.firstAppend_eq g p.val.1 h) J.right p.val.2

private theorem measurable_term (hρ : 0 < D.ρ) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (strict : Bool) (c : Fin 4) :
    Measurable (fun p : J.secondFiber => reuseTerm D (later J p) (ThermalPhaseSchedule.earlier J p) strict c
      (ThermalPhaseSchedule.moved J p) (J.left.sample p.val.1.val.2).creationRanks
      (J.right.sample p.val.2).creationRanks) := by
  have first := crossing_slot_measurable D J.left (measurable_later J)
    (ThermalPhaseSchedule.measurable_earlier J) measurable_subtype_coe.fst.subtype_coe.snd
  have second := crossing_slot_measurable D J.right (measurable_later J)
    (ThermalPhaseSchedule.measurable_earlier J) measurable_subtype_coe.snd
  have mask : MeasurableSet {p : J.secondFiber | rankMask D (later J p) (ThermalPhaseSchedule.earlier J p) c
      (J.left.sample p.val.1.val.2).creationRanks (J.right.sample p.val.2).creationRanks} := by
    simp only [rankMask]
    split_ifs
    · exact first
    · exact first.compl.inter second
    · exact first.compl.inter second.compl
  have moment : Measurable (fun p : J.secondFiber => termMoment D (later J p)
      (ThermalPhaseSchedule.earlier J p) strict c (ThermalPhaseSchedule.moved J p)) := by
    simp only [termMoment]
    split_ifs <;> first
      | exact raw_on_template J hρ
      | exact retimed_on_template J hρ
      | exact (retimed_on_template J hρ).sub (raw_on_template J hρ)
      | exact measurable_const
  have hrepeated (p : J.secondFiber) : repeatMask (ThermalPhaseSchedule.moved J p) =
      repeatedCreation (J.secondCell.template.after.testedOrigin (ThermalPhaseSchedule.firstPair J))
        (J.secondCell.template.after.testedOrigin (ThermalPhaseSchedule.secondPair J)) :=
    repeat_on_template J p
  simp_rw [reuseTerm, hrepeated]
  by_cases occurs : repeatedCreation
      (J.secondCell.template.after.testedOrigin (ThermalPhaseSchedule.firstPair J))
      (J.secondCell.template.after.testedOrigin (ThermalPhaseSchedule.secondPair J))
  · simp only [occurs, true_and]
    exact Measurable.ite mask ((ThermalPhaseSchedule.scalar_on_template J scalar variance).mul moment)
      measurable_const
  · simpa only [occurs, Bool.false_eq_true, false_and, ite_false] using
      (measurable_const : Measurable (fun _ : J.secondFiber => (0 : ℝ)))

private theorem maskedReadout_measurable (g : AllGeometry choices) (hρ : 0 < D.ρ)
    (scalar : AdmissibleRow (responseScalarRow D)) (variance : Measurable (varianceMap D))
    (strict : Bool) (c : Fin 4) :
    Measurable ((J.row g).occupied.indicator (fun z =>
      readout (Marked.NativeSchedule.pipeline choices g F) strict c z.1.1
        ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2))) := by
  let f (z : (ThermalPhaseSchedule.Exterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    readout (Marked.NativeSchedule.pipeline choices g F) strict c z.1.1
      ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2)
  have h (z : J.occupied) : f z.val = sourcePrefactor D true *
      reuseTerm D (later J (J.lift z)) (ThermalPhaseSchedule.earlier J (J.lift z)) strict c
        (ThermalPhaseSchedule.moved J (J.lift z)) (J.left.sample (J.lift z).val.1.val.2).creationRanks
        (J.right.sample (J.lift z).val.2).creationRanks := by
    let p := J.lift z
    have hs : p ∈ J.support := J.lift_support z
    have hz : J.flatten p = z.val := J.flatten_lift z
    change f z.val = sourcePrefactor D true * reuseTerm D (later J p) (ThermalPhaseSchedule.earlier J p)
      strict c (ThermalPhaseSchedule.moved J p) (J.left.sample p.val.1.val.2).creationRanks
      (J.right.sample p.val.2).creationRanks
    rw [← hz]
    change sourcePrefactor D true * reuseTerm D (later J p) (ThermalPhaseSchedule.earlier J p) strict c _
      (J.left.sample p.val.1.val.2).creationRanks
      ((J.row g).secondMove p.val.1.val.1 p.val.1.val.2 p.val.2).creationRanks = _
    rw [secondRanks_flatten J g p hs.1]
    exact congrArg (sourcePrefactor D true * ·) (readout_of_append (later J p)
      (ThermalPhaseSchedule.earlier J p) strict c _ _
      (J.row_firstAppend_flatten g p hs.1) (J.row_secondAppend_flatten g p hs.1 hs.2.1))
  have hm : Measurable (fun z : J.occupied => f z.val) := by
    simp_rw [h]
    exact ((measurable_term J hρ scalar variance strict c).comp J.measurable_lift).const_mul _
  have hd := hm.dite (measurable_const (a := (0 : ℝ))) J.measurableSet_occupied
  convert hd using 1
  funext z
  by_cases hz : z ∈ J.occupied <;> simp [Marked.NativeSchedule.RowIndex.row, f, hz]

end Rows

private theorem termMoment_bound (D : Trial) (p q : Level) (hp : p < 1) (strict : Bool)
    (c : Fin 4) {H : HistoryTree 4} (X : ConnectedSummand H) :
    |termMoment D p q strict c X| ≤ 72 := by
  have raw := QuadraticPhaseSchedule.raw_abs_le D q X
  have retimed := retimedMoment_abs_le D p q hp X
  have diff : |retimedMoment D p q X - physicalSourceMoment D X 2 3 (protectedValue q X)| ≤ 72 :=
    (abs_sub _ _).trans (by linarith)
  simp only [termMoment]
  split_ifs <;> first
    | exact raw.trans (by norm_num)
    | exact retimed.trans (by norm_num)
    | exact diff
    | norm_num

private theorem density_bound {D : Trial} {F : ScheduledAppends D ThermalPhaseSchedule.Exterior 4}
    (rows : ScheduledMoveRows D F) (scalar : PrivateForkGeometry.PrivateForkScalarRowOnV6 D)
    (strict : Bool) (c : Fin 4) (i : Fin rows.rowCount) (y : (ThermalPhaseSchedule.Exterior × (ℝ × ℝ)) × (ℝ × ℝ)) :
    |rows.density (readout F strict c) i y| ≤ 576 * (|sourcePrefactor D true| * (6 * 72)) := by
  let row := rows.cell i
  by_cases hy : y ∈ row.occupied
  · let u := row.firstMove y.1.1 y.1.2
    let v := row.secondMove y.1.1 y.1.2 y.2
    let X := (connected F y.1.1).summand u v
    let M : Marked.SourceMoves D 4 := ⟨F.base y.1.1,F.first y.1.1,u,F.second y.1.1 u,v⟩
    unfold ScheduledMoveRows.density
    rw [indicator_of_mem hy, abs_mul]
    refine mul_le_mul (reservedSourceWeightBound M) ?_ (abs_nonneg _) (by norm_num)
    simp only [readout, abs_mul, reuseTerm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    split
    · rw [abs_mul]
      exact mul_le_mul (ReservedClassSeven.scalarSourceCumulant_abs_six scalar X)
        (termMoment_bound D y.1.1.val.1 y.1.1.val.2 y.1.1.property.2.2 strict c X)
        (abs_nonneg _) (by norm_num)
    · norm_num
  · unfold ScheduledMoveRows.density
    rw [indicator_of_notMem hy, abs_zero]
    positivity

private theorem selected_eq_native {D : Trial} (choices : SourceChoices D)
    (g : AllGeometry choices) (strict : Bool) (c : Fin 4) (z : ThermalPhaseSchedule.Exterior) :
    pairedReusePhaseValueV5 (selection choices g) strict c z.val =
      ScheduledMoveRows.nativeValue (phaseAppends choices g strict)
        (readout (phaseAppends choices g strict) strict c) z := by
  let F := phaseAppends choices g strict
  let pair := selection choices g z.val.1 z.val.2 z.property.1 z.property.2.1 z.property.2.2
  have hz : 0 < z.val.2 ∧ z.val.2 < z.val.1 ∧ z.val.1 < 1 := z.property
  have hA : (if strict then pair.strict.val else pair.tied.val) = connected F z := by
    have h := selection_appends choices g strict z
    cases strict <;> exact h
  unfold pairedReusePhaseValueV5 protectedReuseOnV2
  rw [dite_eq_left hz]
  dsimp only
  rw [hA]
  let A := connected F z
  let atom (u : A.FirstChoice) (v : A.SecondChoice u) :=
    reuseTerm D z.val.1 z.val.2 strict c (A.summand u v) u.creationRanks v.creationRanks
  change _ = A.integral (fun u v => sourcePrefactor D true * atom u v)
  rw [connectedAppendsIntegral_const_mulV4 A atom (sourcePrefactor D true)]
  have zero : A.integral (fun _ _ => 0) = 0 := by
    simpa only [zero_mul] using (connectedAppendsIntegral_const_mulV4 A (fun _ _ => 0) 0)
  fin_cases c <;> cases strict <;>
    simp [atom, firstCrossingReuseWith, secondCrossingReuseWith, offStripReuseWith, rawReuseValue,
      rawReuseMoment, reuseTerm, repeatMask, rankMask, termMoment, ite_self, zero]
  all_goals exact Or.inl (by rfl)

theorem charts {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) (target : ProtectedReuseSelectionV2 D)
    (strict : Bool) (c : Fin 4) :
    Nonempty (PairedAppendExteriorChartV5 D (pairedReusePhaseValueV5 target strict c)) := by
  let native (k : ℕ) (H : HistoryTree k) :=
    SourceConstruction.sourceGeometryNative D H
      (Nat.zero_lt_of_lt (H.original.labels.symm (SKUpper.firstLeaf H.original.tree)).isLt)
  let choices : SourceChoices D := fun k H => (native k H).choose
  let g : AllGeometry choices := fun k H => (native k H).choose_spec
  let F := phaseFamily strict
  let R := scheduledRows choices g F
  let f := readout (Marked.NativeSchedule.pipeline choices g F) strict c
  let _ := Fintype.ofFinite (Marked.NativeSchedule.RowIndex choices F)
  let e := Fintype.equivFin (Marked.NativeSchedule.RowIndex choices F)
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance
    Marked.trialVarianceTransportV4 domain
  have hm : ∀ i : Fin R.rowCount, Measurable ((R.cell i).occupied.indicator (fun z =>
      f z.1.1 ((R.cell i).firstMove z.1.1 z.1.2) ((R.cell i).secondMove z.1.1 z.1.2 z.2))) :=
    fun i => maskedReadout_measurable (e.symm i) g (ThermalPhaseSchedule.section_five_pos domain)
      scalar.admissible scalar.monotone.measurable strict c
  have hs := Marked.NativeSchedule.scheduledRows_supports_of_masked choices g F f hm
    (fun i => ⟨_, density_bound R scalar strict c i⟩)
  refine ⟨scheduledMoveRowsExteriorChart R f (pairedReusePhaseValueV5 target strict c)
    hs.measurableDensity (fun z => ?_) (fun x hx => ?_)⟩
  · rw [phase_eq_of_selection domain target (selection choices g) strict c]
    exact (selected_eq_native choices g strict c z).trans (hs.expands z)
  · have h : ¬ (0 < x.2 ∧ x.2 < x.1 ∧ x.1 < 1) := hx
    simp [pairedReusePhaseValueV5, protectedReuseOnV2, h]

end SKUpper.Route.SignedReusePhaseSchedule
