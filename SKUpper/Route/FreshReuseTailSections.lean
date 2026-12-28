module
public import SKUpper.Route.ProtectedReuseSumOnRows
public import SKUpper.Route.ScheduledSignedSections
import all SKUpper.Route.ScheduledSignedSections
import all SKUpper.Route.FusionUnitScheduledIntegration
import all SKUpper.Route.SignedReusePhaseSchedule
import all SKUpper.MarkedAdapters.PhysicalReuseTransportV2
import all SKUpper.Route.ProtectedReuseSumOnRows
import all SKUpper.Route.MeasuredProtectedComponents
import all SKUpper.Route.ThermalPhaseSchedule
import all SKUpper.Joint.ExceptionalReuseAgreementV6
import all SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
import all SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
import SKUpper.Joint.HardSelectedSiteAgreementV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Filter Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators

namespace SKUpper.Route
namespace FreshReuseTailSections

open Marked.NativeSchedule
open PrivateForkGeometry (withinMoveSectionTestsV6)

set_option backward.isDefEq.respectTransparency false

private def fixedRank {k : ℕ} (H : HistoryTree k) (n : ℕ) : ℝ :=
  if h : ∃ m ∈ H.marks, m.name = n then h.choose.rank.getD 0 else 0

private theorem shiftMark_fixed {k : ℕ} (H : HistoryTree k) (m : HistoryMark H.vertices)
    (hm : m ∈ H.marks) : Marked.NativeSchedule.shiftMark (fixedRank H) m = m := by
  classical
  have h : ∃ t ∈ H.marks, t.name = m.name := ⟨m, hm, rfl⟩
  have same : h.choose = m := H.marksNamed _ h.choose_spec.1 _ hm h.choose_spec.2
  simp only [Marked.NativeSchedule.shiftMark, fixedRank, dite_eq_left h, same]
  cases m with
  | mk name rank vertex => cases rank <;> rfl

private theorem unchangedMarks {k : ℕ} (H : HistoryTree k) :
    H.marks.map (Marked.NativeSchedule.shiftMark (fixedRank H)) = H.marks := by
  calc
    _ = H.marks.map id := List.map_congr_left (shiftMark_fixed H)
    _ = _ := List.map_id _

private def fixedFamily {k : ℕ} (H : HistoryTree k) : Marked.NativeSchedule.HistoryFamily Unit k :=
  { ref := H
    relevel := fun _ => OrderIso.refl Level
    measurable_relevel := fun _ => measurable_const
    ranks := fun _ => fixedRank H
    measurable_ranks := fun _ => measurable_const }

private theorem fixedFamily_eq {k : ℕ} (H : HistoryTree k) : (fixedFamily H).history () = H := by
  change Marked.NativeSchedule.transportHistory H (OrderIso.refl Level) (fixedRank H) = H
  have hmarks := unchangedMarks H
  cases H
  unfold Marked.NativeSchedule.transportHistory Marked.NativeSchedule.shiftHistory
  dsimp only
  congr 1

def tailSummand {k : ℕ} (base : HistoryTree 4) (old : Fin 4 → Fin k)
    (first : Fin k × Fin k) {H : HistoryTree k} (B : AddressedAppend H) : ConnectedSummand base :=
  ⟨B.arity, B.after, B.keep.spin ∘ old,
    (B.keep.spin first.1, B.keep.spin first.2), (B.first,B.second)⟩

open private SignedReusePhaseSchedule.spinTripleOnSchedule_measurable
  SignedReusePhaseSchedule.measurable_retime SignedReusePhaseSchedule.reuseTerm
  SignedReusePhaseSchedule.rankMask SignedReusePhaseSchedule.termMoment
  SignedReusePhaseSchedule.retimedMoment from SKUpper.Route.SignedReusePhaseSchedule
open private classScheduleScalarPairsV6 classScheduleScalar_eq_actualV6
  from SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
open private Marked.spinRead from SKUpper.MarkedAdapters.PhysicalReuseTransportV2
open private transportHistory_originCode originCode from SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
open private pieceSign reusePieces_eq_signedTerm from SKUpper.Route.ProtectedReuseSumOnRows

private theorem raw_eq_spinTriple (D : Trial) (p q : Level) {H : HistoryTree 4}
    (X : ConnectedSummand H) : physicalSourceMoment D X 2 3 (protectedValue q X) =
      SignedReusePhaseSchedule.nativeSpinTriple D p q false id X := by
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
  let test (σ : Fin X.arity → Configuration D.N) := protectedValue q X σ *
    physicalRawPair D G X.first σ * physicalRawPair D G X.second σ
  have htest : Measurable (fun z : ObservedTreeSample D.N X.arity 3 => test z.2.1) :=
    (measurable_of_finite test).comp measurable_snd.fst
  change (∫ z : ObservedTreeSample D.N X.arity 3, test z.2.1 ∂(rawLaw R G.level G.tree).map read) =
    ∫ y, test (Marked.spinRead D.N G y) ∂rawLaw R G.level G.tree
  exact integral_map hread.aemeasurable htest.aestronglyMeasurable

private theorem repeated_origin (a b : TestedOrigin) :
    repeatedCreation (originCode a) (originCode b) = repeatedCreation a b := by
  cases a <;> cases b <;> rfl

section Cell

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {F : Marked.NativeSchedule.HistoryFamily I k} {s : SKUpper.Route.MoveSlot F.ref.vertices k} {c : Marked.NativeSchedule.Patterns D F s} (C : Marked.NativeSchedule.MoveCell c)
  (base : HistoryTree 4) (old : Fin 4 → Fin k) (first : Fin k × Fin k)

theorem scalar_measurable_on_cell (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) :
    Measurable (fun y : Marked.NativeSchedule.PatternFiber c =>
      scalarSourceCumulant D (tailSummand base old first (C.append y)) 0 1) := by
  let G := C.template.after.original
  let time (y : Marked.NativeSchedule.PatternFiber c) (i : ℕ) := C.relevel y (G.level i)
  let names := C.template.keep.spin ∘ old
  let a := (C.template.keep.spin first.1, C.template.keep.spin first.2)
  let b := (C.template.first, C.template.second)
  have h := measurable_reservedScalarCumulantOnScheduleV5 D scalar variance G.tree time
    (fun i => C.measured (G.level i)) (fun j =>
      let ab := classScheduleScalarPairsV6 names a b j
      (G.labels ab.1,G.labels ab.2))
  convert h using 1
  funext y
  exact classScheduleScalar_eq_actualV6 (tailSummand base old first (C.append y))
    ⟨G.depth,G.tree,time y,(C.append y).after.original.schedule,G.labels⟩
    names a b rfl rfl (fun _ => rfl) rfl rfl

theorem spinTriple_measurable_on_cell (hρ : 0 < D.ρ) (p q : Level) (hp : p < 1)
    (retime : Bool) (test : ℝ → ℝ) (htest : Measurable test) :
    Measurable (fun y : Marked.NativeSchedule.PatternFiber c => SignedReusePhaseSchedule.nativeSpinTriple D p q retime test
      (tailSummand base old first (C.append y))) := by
  let G := C.template.after.original
  let time (y : Marked.NativeSchedule.PatternFiber c) (i : ℕ) := SignedReusePhaseSchedule.timeChange retime p q
    (C.relevel y (G.level i))
  have ht (i : ℕ) : Measurable (fun y => time y i) := by
    cases retime
    · exact C.measured (G.level i)
    · exact SignedReusePhaseSchedule.measurable_retime measurable_const measurable_const (C.measured (G.level i))
  have valid (y : Marked.NativeSchedule.PatternFiber c) : Antitone (time y) ∧ time y 0 = 1 ∧ time y G.depth = 0 := by
    cases retime
    · exact (C.append y).after.original.schedule
    · exact (Marked.retimedOriginalV2 p q hp (C.append y).after.original).schedule
  have h := SignedReusePhaseSchedule.spinTripleOnSchedule_measurable D hρ G.tree G.labels time ht valid
    (fun _ => q) measurable_const (C.template.keep.spin ∘ old)
    (C.template.keep.spin first.1, C.template.keep.spin first.2) (C.template.first,C.template.second)
    test htest
  convert h using 1
  funext y
  rfl

private theorem repeat_on_cell (y : Marked.NativeSchedule.PatternFiber c) :
    SignedReusePhaseSchedule.repeatMask (tailSummand base old first (C.append y)) =
      SignedReusePhaseSchedule.repeatMask (tailSummand base old first C.template) := by
  let G := C.template.after
  let a := (C.template.keep.spin first.1, C.template.keep.spin first.2)
  let b := (C.template.first, C.template.second)
  let e := C.relevel y
  let r := C.output.ranks y
  change repeatedCreation ((Marked.NativeSchedule.transportHistory G e r).testedOrigin a)
    ((Marked.NativeSchedule.transportHistory G e r).testedOrigin b) = repeatedCreation (G.testedOrigin a) (G.testedOrigin b)
  have ha : originCode ((Marked.NativeSchedule.transportHistory G e r).testedOrigin a) =
      originCode (G.testedOrigin a) := transportHistory_originCode G e r a
  have hb : originCode ((Marked.NativeSchedule.transportHistory G e r).testedOrigin b) =
      originCode (G.testedOrigin b) := transportHistory_originCode G e r b
  rw [← repeated_origin, ha, hb, repeated_origin]

private theorem readout_measurable_on_cell (hρ : 0 < D.ρ) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (p q : Level) (hp : p < 1)
    (strict : Bool) (j : Fin 4) (ranks : List ℝ) :
    Measurable (fun y : Marked.NativeSchedule.PatternFiber c => pieceSign strict j * SignedReusePhaseSchedule.reuseTerm D p q
      strict j (tailSummand base old first (C.append y)) ranks (s.sample y.val.2).creationRanks) := by
  let X (y : Marked.NativeSchedule.PatternFiber c) := tailSummand base old first (C.append y)
  have raw : Measurable (fun y => physicalSourceMoment D (X y) 2 3 (protectedValue q (X y))) := by
    simp_rw [raw_eq_spinTriple D p q]
    exact spinTriple_measurable_on_cell C base old first hρ p q hp false id measurable_id
  have collapsed : Measurable (fun y => SignedReusePhaseSchedule.retimedMoment D p q (X y)) :=
    spinTriple_measurable_on_cell C base old first hρ p q hp true id measurable_id
  have moment : Measurable (fun y => SignedReusePhaseSchedule.termMoment D p q strict j (X y)) := by
    simp only [SignedReusePhaseSchedule.termMoment]
    split_ifs <;> first | exact raw | exact collapsed | exact collapsed.sub raw | exact measurable_const
  have second := SignedReusePhaseSchedule.crossing_slot_measurable D s
    (measurable_const (a := p)) (measurable_const (a := q))
    (show Measurable (fun y : Marked.NativeSchedule.PatternFiber c => y.val.2) from measurable_subtype_coe.snd)
  have mask : MeasurableSet {y : Marked.NativeSchedule.PatternFiber c | SignedReusePhaseSchedule.rankMask D p q j
      ranks (s.sample y.val.2).creationRanks} := by
    simp only [SignedReusePhaseSchedule.rankMask]
    split_ifs
    · by_cases h : isCrossing D p q ranks <;> simp [h]
    · by_cases h : isCrossing D p q ranks
      · simp [h]
      · simpa only [h, not_false_eq_true, true_and] using second
    · by_cases h : isCrossing D p q ranks
      · simp [h]
      · simp only [h, not_false_eq_true, true_and]
        convert second.compl using 1
        ext y
        rfl
  apply Measurable.const_mul
  simp_rw [SignedReusePhaseSchedule.reuseTerm, repeat_on_cell C base old first]
  by_cases hr : SignedReusePhaseSchedule.repeatMask (tailSummand base old first C.template) = true
  · simp only [hr, true_and]
    exact Measurable.ite mask ((scalar_measurable_on_cell C base old first scalar variance).mul moment)
      measurable_const
  · simp only [hr, Bool.false_eq_true, false_and, ite_false]
    exact measurable_const

end Cell

open private sample_canonical canonical_canonical from SKUpper.Route.FusionUnitScheduledIntegration
open private rankedSections_of_borel from SKUpper.Route.ScheduledSignedSections

private def tailRead {D : Trial} {k : ℕ} {H : HistoryTree k} (S : AddressedSource D H)
    (base : HistoryTree 4) (old : Fin 4 → Fin k) (first : Fin k × Fin k)
    (p q : Level) (strict : Bool) (j : Fin 4) (ranks : List ℝ) (v : WithinMove H.vertices k) : ℝ :=
  pieceSign strict j * SignedReusePhaseSchedule.reuseTerm D p q strict j
    (tailSummand base old first (v.apply S)) ranks v.creationRanks

private theorem sourceAt_tail_borel {D : Trial} {k : ℕ} (choices : SourceChoices D)
    (F : Marked.NativeSchedule.HistoryFamily Unit k) (base : HistoryTree 4)
    (old : Fin 4 → Fin k) (first : Fin k × Fin k)
    (hρ : 0 < D.ρ) (scalar : AdmissibleRow (responseScalarRow D)) (variance : Measurable (varianceMap D))
    (p q : Level) (hp : p < 1) (strict : Bool) (j : Fin 4) (ranks : List ℝ) :
    FusionUnitMoveMeasurableV5 (D := D) (F.history ())
      (tailRead (Marked.NativeSchedule.sourceAt choices F ()) base old first p q strict j ranks) := by
  apply fusionUnitMoveMeasurable_of_slotMeasurable
  intro s
  let Part := Marked.NativeSchedule.Patterns D F s
  let _ := Fintype.ofFinite Part
  let rank (w : ℝ × ℝ) : Unit × (ℝ × ℝ) := ((),s.canonical w)
  have hrank : Measurable rank := measurable_const.prodMk (Marked.NativeSchedule.measurable_canonical s)
  let K (a : Part) : Set (ℝ × ℝ) := {w | s.pattern D F (rank w) = a.val}
  have hK (a : Part) : MeasurableSet (K a) :=
    measurableSet_eq_fun ((s.measurable_pattern D F).comp hrank) measurable_const
  let value (a : Part) (y : Marked.NativeSchedule.PatternFiber a) := pieceSign strict j *
    SignedReusePhaseSchedule.reuseTerm D p q strict j (tailSummand base old first
      ((Marked.NativeSchedule.cellOf choices a).append y)) ranks (s.sample y.val.2).creationRanks
  have hvalue (a : Part) : Measurable (value a) := readout_measurable_on_cell
    (Marked.NativeSchedule.cellOf choices a) base old first hρ scalar variance p q hp strict j ranks
  let row (a : Part) (w : ℝ × ℝ) := if h : w ∈ K a then value a ⟨rank w,h⟩ else 0
  have hrow (a : Part) : Measurable (row a) := by
    let read (w : K a) : Marked.NativeSchedule.PatternFiber a := ⟨rank w.val,w.property⟩
    have hread : Measurable read := (hrank.comp measurable_subtype_coe).subtype_mk
    exact ((hvalue a).comp hread).dite measurable_const (hK a)
  have heq (w : ℝ × ℝ) :
      tailRead (Marked.NativeSchedule.sourceAt choices F ()) base old first p q strict j ranks (s.sample w) =
        ∑ a : Part, row a w := by
    let a : Part := Marked.NativeSchedule.pointPattern D F s (rank w)
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · let y : Marked.NativeSchedule.PatternFiber a := ⟨rank w,rfl⟩
      have h : w ∈ K a := rfl
      have happ := Marked.NativeSchedule.sourceAt_sample choices a y
        (canonical_canonical s w)
      rw [show row a w = value a y from dite_eq_left h]
      unfold tailRead
      rw [← sample_canonical s w, happ]
    · intro b _ hne
      have h : w ∉ K b := fun hb => hne (Subtype.ext hb.symm)
      exact dite_eq_right h
  simp_rw [heq]
  exact Finset.measurable_fun_sum _ (fun a _ => hrow a)

private theorem rankedSections_tail_cast {D : Trial} {k : ℕ} {H J : HistoryTree k}
    (h : H = J) (S : AddressedSource D H) (base : HistoryTree 4) (old : Fin 4 → Fin k)
    (first : Fin k × Fin k) (p q : Level) (strict : Bool) (j : Fin 4) (ranks : List ℝ)
    (hm : Marked.RankedSourceSections D H.skeleton
      (withinMoveSectionTestsV6 (tailRead S base old first p q strict j ranks))) :
    Marked.RankedSourceSections D J.skeleton
      (withinMoveSectionTestsV6 (tailRead (h ▸ S : AddressedSource D J) base old first p q strict j ranks)) := by
  cases h
  exact hm

open private Marked.nativeSpinLaw Marked.collapsedSpinTest Marked.measurable_spinRead
  from SKUpper.MarkedAdapters.PhysicalReuseTransportV2
open private spinIntegral_eq_of_namedMeets repeatedMask_eq_of_codes scalarSourceCumulant_eq_of_trial
  from SKUpper.Joint.ExceptionalReuseAgreementV6

private theorem retimed_eq_of_relabel {D : Trial} {H J : HistoryTree 4} {strict : Bool} {c : Fin 13}
    {X : ConnectedSummand H} {Y : ConnectedSummand J} (R : ReservedClassTermRelabelV6 D strict c X Y)
    (p q : Level) (hp : p < 1) :
    SignedReusePhaseSchedule.retimedMoment D p q X = SignedReusePhaseSchedule.retimedMoment D p q Y := by
  have expanded {B : HistoryTree 4} (Z : ConnectedSummand B) :
      SignedReusePhaseSchedule.retimedMoment D p q Z =
        ∫ σ, Marked.collapsedSpinTest D p q Z σ
          ∂Marked.nativeSpinLaw (physicalRow D) (Marked.retimedOriginalV2 p q hp Z.history.original) := by
    unfold Marked.nativeSpinLaw
    rw [integral_map (Marked.measurable_spinRead _ _).aemeasurable
      (measurable_of_finite (Marked.collapsedSpinTest D p q Z)).aestronglyMeasurable]
    rfl
  rw [expanded X, expanded Y]
  exact spinIntegral_eq_of_namedMeets D
    (Marked.retimedOriginalV2 p q hp X.history.original)
    (Marked.retimedOriginalV2 p q hp Y.history.original)
    (Nat.zero_lt_of_lt (X.original 0).isLt) R.spin
    (fun i j => congrArg (retimeExterior p q) (R.meets i j)) _ _ (by
      intro σ
      have h₁ := R.meets X.first.1 X.first.2
      have h₂ := R.meets X.second.1 X.second.2
      rw [R.first] at h₁
      rw [R.second] at h₂
      simp only [Marked.collapsedSpinTest, protectedValue, Function.comp_apply,
        ← R.original, ← congrArg Prod.fst R.first, ← congrArg Prod.snd R.first,
        ← congrArg Prod.fst R.second, ← congrArg Prod.snd R.second, Equiv.symm_apply_apply]
      rw [← h₁, ← h₂])

private theorem tailRead_eq_of_legal {D : Trial} {K : Constants D.β} {tag : TrialClass} {k : ℕ}
    {H : HistoryTree k} (dom : SectionFive D K tag) (S T : AddressedSource D H)
    (geoS : CanonicalAppendGeometry S) (geoT : CanonicalAppendGeometry T)
    (base : HistoryTree 4) (old : Fin 4 → Fin k) (first : Fin k × Fin k)
    (p q : Level) (hp : p < 1) (strict : Bool) (c : Fin 4) (ranks : List ℝ)
    (v : WithinMove H.vertices k) (hv : ReservedMoveLegalV4 D H v) :
    tailRead S base old first p q strict c ranks v = tailRead T base old first p q strict c ranks v := by
  let R : ReservedSkeletonRelabelV7 H.skeleton H.skeleton :=
    ⟨Equiv.refl _,Equiv.refl _,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  let w := v.mapNamesV6 R.spin R.rankEquiv
  have address (a : AddressChoice H.vertices) : R.rankEquiv a = a := by cases a <;> rfl
  have hw : w = v := by
    change v.mapNamesV6 R.spin R.rankEquiv = v
    cases v <;> simp [WithinMove.mapNamesV6, address, R]
  let rel := reservedCanonicalMoveRelabelV9 R S T geoS geoT v hv
  let X := tailSummand base old first (v.apply S)
  let Y := tailSummand base old first (w.apply T)
  let e : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton := rel.geometry
  have hold (i : Fin 4) : e.spin (X.original i) = Y.original i := rel.keepSpin (old i)
  have hfirst : (e.spin X.first.1, e.spin X.first.2) = Y.first :=
    Prod.ext (rel.keepSpin first.1) (rel.keepSpin first.2)
  have hsecond : (e.spin X.second.1, e.spin X.second.2) = Y.second := Prod.ext rel.first rel.second
  have meets (i j : Fin X.arity) :
      pairMeet X.history.original (i,j) = pairMeet Y.history.original (e.spin i,e.spin j) := by
    have hX := sameOriginalTerminal_of_contraction X.history.vertices X.arity X.history.skeleton
      X.history.original ⟨X.history.contraction⟩ i j
    have hY := sameOriginalTerminal_of_contraction Y.history.vertices Y.arity Y.history.skeleton
      Y.history.original ⟨Y.history.contraction⟩ (e.spin i) (e.spin j)
    have hs := e.addressMeet_eq (X.history.skeleton.terminal i,1) (X.history.skeleton.terminal j,1)
    change addressMeet Y.history.skeleton (e.vertex (X.history.skeleton.terminal i),1)
        (e.vertex (X.history.skeleton.terminal j),1) = _ at hs
    rw [e.terminal, e.terminal] at hs
    exact hX.trans (hs.symm.trans hY.symm)
  have marked := reservedCanonicalAppendMarksV11 R S T geoS geoT strict (fun _ => rfl) rfl v hv rel
  have code {a : Fin X.arity × Fin X.arity} {b : Fin Y.arity × Fin Y.arity}
      (eq : (e.spin a.1,e.spin a.2) = b) : reservedOriginCodeV11 strict (X.history.testedOrigin a) =
        reservedOriginCodeV11 strict (Y.history.testedOrigin b) :=
    (reservedMatchedMarks_originCodeV15 e strict marked.1 a.1 a.2).trans
      (congrArg (fun pair => reservedOriginCodeV11 strict (Y.history.testedOrigin pair)) eq)
  have code₁ := code hfirst
  have code₂ := code hsecond
  let law : ReservedClassTermRelabelV6 D strict 11 X Y :=
    ⟨e.spin,hold,hfirst,hsecond,meets,fun a b s => by
      rw [← reservedComponentClass_originCodeV11 strict (X.history.testedOrigin X.first)
        (X.history.testedOrigin X.second) a b s, code₁, code₂, reservedComponentClass_originCodeV11],
      reservedPhysicalSummandLaw_of_namesAndMeetsV10 D X Y e.spin hold hfirst hsecond meets⟩
  have same : SignedReusePhaseSchedule.repeatMask X = SignedReusePhaseSchedule.repeatMask Y :=
    repeatedMask_eq_of_codes code₁ code₂
  have scalar := scalarSourceCumulant_eq_of_trial law dom
  have raw := law.rawPhysicalMoment_eq q
  have retimed := retimed_eq_of_relabel law p q hp
  calc
    _ = tailRead T base old first p q strict c ranks w := by
      change pieceSign strict c * SignedReusePhaseSchedule.reuseTerm D p q strict c X ranks v.creationRanks =
        pieceSign strict c * SignedReusePhaseSchedule.reuseTerm D p q strict c Y ranks w.creationRanks
      rw [show w.creationRanks = v.creationRanks from congrArg WithinMove.creationRanks hw]
      simp [SignedReusePhaseSchedule.reuseTerm, SignedReusePhaseSchedule.termMoment, same, scalar, raw, retimed]
    _ = _ := congrArg (tailRead T base old first p q strict c ranks) hw

private theorem rankedSections_congr_legal {D : Trial} {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    {f g : WithinMove H.vertices k → ℝ}
    (h : ∀ v, ReservedMoveLegalV4 D H v → f v = g v)
    (hg : Marked.RankedSourceSections D H.skeleton (withinMoveSectionTestsV6 g)) :
    Marked.RankedSourceSections D H.skeleton (withinMoveSectionTestsV6 f) := by
  let ω := addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure (freeRanks D.s) := finiteRanks D
  have ha : ∀ᵐ a ∂ω, legalChoice D H.skeleton a := (addressRankMeasureLaw D H.vertices k H.skeleton hk).2.1
  have hw : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
  refine ⟨?_, ?_, ?_, ?_, aestronglyMeasurable_const⟩
  · intro i
    exact (hg.1 i).congr (ha.mono fun a ha => (h (.oldFresh i a) ha).symm)
  · apply hg.2.1.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha, Measure.quasiMeasurePreserving_snd.ae ha]
      with ab h₁ h₂
    exact (h (.separate ab.1 ab.2) ⟨h₁,h₂⟩).symm
  · exact hg.2.2.1.congr (ha.mono fun a ha => congrArg (cdf D (choiceAddress D H.skeleton a).2 * ·)
      (h (.same a) ha).symm)
  · apply hg.2.2.2.1.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha, Measure.quasiMeasurePreserving_snd.ae hw]
      with aw h₁ h₂
    by_cases cut : (choiceAddress D H.skeleton aw.1).2 < freeQuantile D aw.2
    · simpa only [withinMoveSectionTestsV6, ite_eq_left cut] using
        (h (.branch aw.1 aw.2) ⟨h₁,h₂,cut⟩).symm
    · simp only [withinMoveSectionTestsV6, ite_eq_right cut]

open private nativeChoices nativeGeometry from SKUpper.Route.MeasuredProtectedComponents
open private ThermalPhaseSchedule.section_five_pos from SKUpper.Route.ThermalPhaseSchedule

private theorem sourceGeometry_cast {D : Trial} {k : ℕ} {H J : HistoryTree k} (h : H = J)
    {S : AddressedSource D H} (hs : CanonicalAppendGeometry S) :
    CanonicalAppendGeometry (h ▸ S : AddressedSource D J) := by
  cases h
  exact hs

theorem fixedFirstReuseSections {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : SectionFive D K tag) (p q : Level) (hp : p < 1) (A : ConnectedAppends D 4)
    (strict : Bool) (c : Fin 4) (u : A.FirstChoice) :
    Marked.RankedSourceSections D (u.apply A.first).after.skeleton
      (withinMoveSectionTestsV6 (ProtectedReuseChoiceV2.reusePieces D p q A strict c u)) := by
  let U := u.apply A.first
  let H := U.after
  let F := fixedFamily H
  let X := Marked.NativeSchedule.sourceAt (nativeChoices D) F ()
  let eq := fixedFamily_eq H
  let S : AddressedSource D H := eq ▸ X
  let old := U.keep.spin
  let first := (U.first,U.second)
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 dom
  have hB := sourceAt_tail_borel (nativeChoices D) F A.base old first
    (ThermalPhaseSchedule.section_five_pos dom) scalar.admissible scalar.monotone.measurable
    p q hp strict c u.creationRanks
  have hX := rankedSections_of_borel (F.history ())
    (tailRead X A.base old first p q strict c u.creationRanks) hB
  have hS := rankedSections_tail_cast eq X A.base old first p q strict c u.creationRanks hX
  have hGeo : CanonicalAppendGeometry S := sourceGeometry_cast eq
    (Marked.NativeSchedule.sourceAt_geometry (nativeChoices D) (nativeGeometry D) F ())
  apply rankedSections_congr_legal H (Nat.zero_lt_of_lt U.first.isLt) _ hS
  intro v hv
  rw [reusePieces_eq_signedTerm]
  exact tailRead_eq_of_legal dom (A.second u) S (A.secondGeometry u) hGeo A.base old first
    p q hp strict c u.creationRanks v hv

end FreshReuseTailSections

export FreshReuseTailSections (fixedFirstReuseSections)

end SKUpper.Route
