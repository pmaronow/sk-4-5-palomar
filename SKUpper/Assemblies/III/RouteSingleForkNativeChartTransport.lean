module
public import SKUpper.Assemblies.III.RouteSingleForkNativeChart
public import SKUpper.Assemblies.III.RouteSingleForkNativeChildIndex
public import SKUpper.Assemblies.III.RouteSingleForkNativeChildTransport
public import SKUpper.Assemblies.III.RouteSingleForkNativeStem
import all SKUpper.Assemblies.III.RouteSingleForkNativeCut
import all SKUpper.Assemblies.III.RouteSingleForkNativeChildTransport
import all SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open MeasureTheory ProbabilityTheory Set SKUpper.Marked
open scoped Classical ENNReal ProbabilityTheory

namespace SKUpper.Route

open Marked.NativeSchedule
open NativeCut
open private originalTree_eq_cut from SKUpper.Assemblies.III.RouteSingleForkNativeCut
open private spinAddress_nonempty from SKUpper.Assemblies.III.RouteSingleForkNativeChildTransport

set_option backward.isDefEq.respectTransparency false

variable {D : Trial} {choices : SourceChoices D}
variable (J : Marked.NativeSchedule.RowIndex choices singleForkFamily) (w v : ℝ × ℝ)

private theorem chartClock_relevelTo (a b : SingleForkExterior) :
    ∃ change : Level ≃o Level, change ∘ singleForkChartClock J w v a = singleForkChartClock J w v b := by
  let p := singleForkFinalFiberAt J w v a
  let q := singleForkFinalFiberAt J w v b
  let E := (J.secondCell.relevel p).symm.trans (J.secondCell.relevel q)
  refine ⟨E,funext fun i => ?_⟩
  change (J.secondCell.relevel q) ((J.secondCell.relevel p).symm
    (J.secondCell.relevel p ((singleForkChartTree J).level i))) =
      J.secondCell.relevel q ((singleForkChartTree J).level i)
  rw [OrderIso.symm_apply_apply]

private theorem clockChild_retime {m d : ℕ} {U : FiniteTerminalGenealogy m}
    {V : FiniteTerminalGenealogy d} {clock nextClock : ℕ → Level}
    (C : ClockChild clock U V) (e : Level ≃o Level) (he : e ∘ clock = nextClock) :
    ∃ C' : ClockChild nextClock U V, C'.label = C.label := by
  subst nextClock
  exact ⟨C.relevel e,C.label_relevel e⟩

theorem singleForkChartChild_transport (g : AllGeometry choices) (nonempty : J.occupied.Nonempty)
    {a b : SingleForkExterior} (ha : a ∈ singleForkScheduledClockCell J w v)
    (hb : b ∈ singleForkScheduledClockCell J w v) (hab : a.val ≤ b.val)
    {d c : ℕ} (C : NativeCut d (singleForkChartTree J).depth)
    (U : FiniteTerminalGenealogy d) (V : FiniteTerminalGenealogy c)
    (eShape : (singleForkChartTree J).tree = C.plug U)
    (hA : singleForkChartClock J w v a d = a.val)
    (hB : singleForkChartClock J w v b d = b.val)
    (A : ClockChild (singleForkChartClock J w v a) U V) :
    let R := physicalRow D
    let clock := singleForkChartClock J w v a
    let nextClock := singleForkChartClock J w v b
    ∃ B : ClockChild nextClock U V, B.label = A.label ∧
      (clockChildProduct R clock U).map A.project =
        rowSpinKernel R clock (rowScheduleKernel R clock) V ∧
      (clockChildProduct R nextClock U).map B.project =
        rowSpinKernel R nextClock (rowScheduleKernel R nextClock) V ∧
      NativeCut.terminalKernel R clock V =
        NativeCut.terminalKernel R nextClock V ∘ₖ rowFieldEndpointV3 R a.val b.val := by
  intro R clock nextClock
  let T := singleForkChartTree J
  let e := observedLabels T C U eShape
  let X (q : SingleForkExterior) := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
  let Ga := (X a).history.original
  let Gb := (X b).history.original
  let hR := physicalSourceRow_admissible D
  obtain ⟨move,hMove⟩ := chartClock_relevelTo J w v a b
  obtain ⟨B,hLabels⟩ := clockChild_retime A move hMove
  have hLabelMeet (q : SingleForkExterior) (i j : SpinAddress V) :
      pairMeet (X q).history.original
        (e.symm (C.suffixLeaf U (A.label i)),e.symm (C.suffixLeaf U (A.label j))) =
      meetLevel (singleForkChartClock J w v q) i j := by
    let G := (X q).history.original
    have hG := originalTree_eq_cut G C U eShape
    change pairMeet G _ = _
    rw [hG,pairMeet]
    change meetLevel (singleForkChartClock J w v q)
      (e (e.symm (C.suffixLeaf U (A.label i)))) (e (e.symm (C.suffixLeaf U (A.label j)))) = _
    simp only [Equiv.apply_symm_apply,meetLevel,C.suffixLeaf_commonDepth,A.contactDepth_eq]
  have hFixed : ForkTimesFixed clock nextClock V := ForkTimesFixed.of_meets V fun i j => by
    rw [← hLabelMeet a i j,← hLabelMeet b i j]
    apply singleForkFinalLabelMeet_eq_of_ne J w v g nonempty ha hb
    rw [hLabelMeet a i j,← hA]
    have hTop : clock d < 1 := by
      change singleForkChartClock J w v a d < 1
      rw [hA]
      exact a.property.2
    exact (A.meet_gt Ga.schedule.1 Ga.schedule.2.1 hTop i j).ne'
  have hca : clock c = a.val := A.depth_eq.trans hA
  have hcb : nextClock c = b.val := B.depth_eq.trans hB
  have hLe : clock c ≤ nextClock c := by
    rw [hca,hcb]
    exact hab
  have hTransport := terminalKernel_transport V R hR clock nextClock Ga.schedule.2.1 Gb.schedule.2.1
    Ga.schedule.1 Gb.schedule.1 hFixed hLe
  rw [hca,hcb] at hTransport
  exact ⟨B,hLabels,A.map_clockChildProduct R hR Ga.schedule.1,
    B.map_clockChildProduct R hR Gb.schedule.1,hTransport⟩

@[expose] def chartEntranceLaw {m d c j : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (R : CascadeRow m) (clock : ℕ → Level) :
    Measure (B.State m) :=
  (rawLaw R clock (B.plug (P.plug U))).map
    (fun z => let w := B.rawRead (P.plug U) R clock id z
      (w.1.1,P.entrance R clock U (w.1.2,w.2)))

theorem chartEntranceLaw_transport {m d c j n : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (R : CascadeRow m) (hR : AdmissibleRow R)
    (clock nextClock : ℕ → Level)
    (hc : Antitone clock) (hn : Antitone nextClock) (h0 : clock 0 = 1) (hn0 : nextClock 0 = 1)
    (hj : clock j = 0) (hnj : nextClock j = 0)
    (e : Fin n ≃ SpinAddress B.stem) (u : SpinAddress (finiteCascadeLinearTerminalTree c))
    (hLevel : clock c = nextClock c)
    (hMeet : ∀ i j : Fin n, meetLevel clock (e i) (e j) = meetLevel nextClock (e i) (e j))
    (hab : clock d ≤ nextClock d) :
    let κ : Kernel (B.State m) (B.State m) :=
      Kernel.id ∥ₖ rowFieldEndpointV3 R (clock d) (nextClock d)
    IsMarkovKernel κ ∧ chartEntranceLaw B P U R nextClock = κ ∘ₘ chartEntranceLaw B P U R clock := by
  intro κ
  have hν := B.stemLaw_eq_of_fixed_contacts B R hR clock nextClock hc hn h0 hn0 hj hnj e e
    (Equiv.refl _) u u (fun _ => rfl) rfl hLevel hMeet
  have hId : (Prod.map (fun (σ : B.SideSpins m) => σ ∘ Equiv.refl _) (id : RowEntrance m → _)) =
    id := by
    funext x
    rfl
  rw [hId,Measure.map_id] at hν
  let _ := nativeEndpoint_markov R hR _ _ hab
  let _ := nativeEndpoint_markov R hR _ _ (hc P.depth_le)
  let _ := nativeEndpoint_markov R hR _ _ (hn P.depth_le)
  refine ⟨inferInstance,?_⟩
  rw [chartEntranceLaw,chartEntranceLaw,B.stemLaw_eq_unaryAdvance P U R hR nextClock hn hn0 hnj,
    B.stemLaw_eq_unaryAdvance P U R hR clock hc h0 hj,← hν]
  change _ = (Kernel.id ∥ₖ rowFieldEndpointV3 R (clock d) (nextClock d)) ∘ₘ
    ((Kernel.id ∥ₖ rowFieldEndpointV3 R (clock c) (clock d)) ∘ₘ _)
  rw [Measure.comp_assoc,Kernel.parallelComp_comp_parallelComp,Kernel.id_comp,
    rowFieldEndpointV3_comp R hR _ _ _ (hc P.depth_le) hab,hLevel]

private theorem sideSuffix_commonLevel_eq {d j : ℕ} (C : NativeCut d j)
    (U V : FiniteTerminalGenealogy d) (s : C.SideLabel) (a : SpinAddress U) (b : SpinAddress V) :
    observationCommonLevel (C.plug U) (C.sideLeaf U s) (C.suffixLeaf U a) =
      observationCommonLevel (C.plug V) (C.sideLeaf V s) (C.suffixLeaf V b) := by
  induction C with
  | here => exact s.elim
  | advance C ih => exact ih s
  | left C T ih =>
    rcases s with s | s
    · exact ih s
    · rfl
  | right T C ih =>
    rcases s with s | s
    · rfl
    · exact ih s

private theorem sidePair_commonLevel_eq {d j : ℕ} (C : NativeCut d j)
    (U V : FiniteTerminalGenealogy d) (s t : C.SideLabel) :
    observationCommonLevel (C.plug U) (C.sideLeaf U s) (C.sideLeaf U t) =
      observationCommonLevel (C.plug V) (C.sideLeaf V s) (C.sideLeaf V t) := by
  induction C with
  | here => exact s.elim
  | advance C ih => exact ih s t
  | left C T ih =>
    rcases s with s | s <;> rcases t with t | t
    · exact ih s t
    · rfl
    · rfl
    · rfl
  | right T C ih =>
    rcases s with s | s <;> rcases t with t | t
    · rfl
    · rfl
    · rfl
    · exact ih s t

private theorem sideDepth_has_label {d j : ℕ} (C : NativeCut d j)
    (U : FiniteTerminalGenealogy d) (u : SpinAddress U) (n : ℕ) (hn : n ∈ C.sideDepths) :
    ∃ s : C.SideLabel, observationCommonLevel (C.plug U) (C.sideLeaf U s) (C.suffixLeaf U u) = n := by
  induction C with
  | here => exact (List.not_mem_nil hn).elim
  | advance C ih => exact ih hn
  | @left j C T ih =>
    rcases List.mem_cons.mp hn with rfl | hs
    · obtain ⟨s⟩ := spinAddress_nonempty T
      exact ⟨Sum.inr s,rfl⟩
    · obtain ⟨s,hs⟩ := ih hs
      exact ⟨Sum.inl s,hs⟩
  | @right j T C ih =>
    rcases List.mem_cons.mp hn with rfl | hs
    · obtain ⟨s⟩ := spinAddress_nonempty T
      exact ⟨Sum.inl s,rfl⟩
    · obtain ⟨s,hs⟩ := ih hs
      exact ⟨Sum.inr s,hs⟩

private theorem unary_ghost_eq {d c : ℕ} (P : UnaryTail d c) :
    P.plug (finiteCascadeLinearTerminalTree d) = finiteCascadeLinearTerminalTree c := by
  induction P with
  | here => rfl
  | advance P ih => exact congrArg FiniteTerminalGenealogy.advance ih

private theorem ghost_addresses_subsingleton (d : ℕ) :
    Subsingleton (SpinAddress (finiteCascadeLinearTerminalTree d)) := by
  induction d with
  | zero => exact inferInstanceAs (Subsingleton Unit)
  | succ d ih => exact ih

private theorem spinAddress_finite {d : ℕ} (U : FiniteTerminalGenealogy d) : Finite (SpinAddress U) := by
  induction U with
  | leaf => exact inferInstanceAs (Finite Unit)
  | advance U ih => exact ih
  | fork U V ihU ihV =>
    let _ := ihU
    let _ := ihV
    exact inferInstanceAs (Finite (SpinAddress U ⊕ SpinAddress V))

theorem singleForkChartStem_contacts_fixed (g : AllGeometry choices) (nonempty : J.occupied.Nonempty)
    {a b : SingleForkExterior} (ha : a ∈ singleForkScheduledClockCell J w v)
    (hb : b ∈ singleForkScheduledClockCell J w v)
    (unique : let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v a)
      ∀ i, X.history.skeleton.level i = a.val → i = X.history.testedVertex (X.original 0,X.original 1))
    {d : ℕ} (C : NativeCut d (singleForkChartTree J).depth)
    (U : FiniteTerminalGenealogy d) (h : (singleForkChartTree J).tree = C.plug U)
    (u : SpinAddress U) (hPath : (observedLabels (singleForkChartTree J) C U h)
      (singleForkChartRoles J 0) = C.suffixLeaf U u)
    (hSide : let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v a)
      let e := observedLabels (singleForkChartTree J) C U h
      ∀ s : C.SideLabel, pairMeet X.history.original (e.symm (C.sideLeaf U s),X.original 0) < a.val) :
    let clock := singleForkChartClock J w v a
    let nextClock := singleForkChartClock J w v b
    (∀ i j : SpinAddress C.stem, meetLevel clock i j = meetLevel nextClock i j) ∧
      ∀ n ∈ C.sideDepths, clock n = nextClock n := by
  intro clock nextClock
  let T := singleForkChartTree J
  let ghost := finiteCascadeLinearTerminalTree d
  let X (q : SingleForkExterior) := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
  let e := observedLabels T C U h
  have hp₀ : e.symm (C.suffixLeaf U u) = singleForkChartRoles J 0 := by
    rw [← hPath,Equiv.symm_apply_apply]
  have eqContact (q : SingleForkExterior) (i j : SpinAddress (C.plug U)) :
      pairMeet (X q).history.original (e.symm i,e.symm j) =
        meetLevel (singleForkChartClock J w v q) i j := by
    let G := (X q).history.original
    have hG := originalTree_eq_cut G C U h
    change pairMeet G _ = _
    rw [hG,pairMeet]
    change meetLevel (singleForkChartClock J w v q) (e (e.symm i)) (e (e.symm j)) = _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have fixedSideAgainstArm (s : C.SideLabel) :
      meetLevel clock (C.sideLeaf U s) (C.suffixLeaf U u) =
        meetLevel nextClock (C.sideLeaf U s) (C.suffixLeaf U u) := by
    rw [← eqContact a,← eqContact b,hp₀]
    exact singleForkFinalLabelMeet_eq_of_ne J w v g nonempty ha hb _ _ (hSide s).ne
  have fixedSidePair (s t : C.SideLabel) :
      meetLevel clock (C.sideLeaf U s) (C.sideLeaf U t) =
        meetLevel nextClock (C.sideLeaf U s) (C.sideLeaf U t) := by
    rw [← eqContact a,← eqContact b]
    apply singleForkFinalLabelMeet_eq_of_ne J w v g nonempty ha hb
    intro hTie
    have hOrig := singleForkFinal_originalMeet J w v ha
    obtain ⟨hIn,_,_⟩ := splitContact_has_two_children (X a) hOrig unique hTie
    exact (hSide s).not_ge (show _ from hIn)
  have hs (s : C.SideLabel) (z : SpinAddress ghost) :
      meetLevel clock (C.sideLeaf ghost s) (C.suffixLeaf ghost z) =
        meetLevel nextClock (C.sideLeaf ghost s) (C.suffixLeaf ghost z) := by
    change clock (observationCommonLevel _ _ _) = nextClock (observationCommonLevel _ _ _)
    rw [sideSuffix_commonLevel_eq C ghost U s z u]
    exact fixedSideAgainstArm s
  constructor
  · intro i j
    obtain ⟨i,rfl⟩ := (C.labelEquiv ghost).surjective i
    obtain ⟨j,rfl⟩ := (C.labelEquiv ghost).surjective j
    rcases i with i | i <;> rcases j with j | j
    · change clock (observationCommonLevel (C.plug ghost) (C.sideLeaf ghost i) (C.sideLeaf ghost j)) =
        nextClock (observationCommonLevel (C.plug ghost) (C.sideLeaf ghost i) (C.sideLeaf ghost j))
      rw [sidePair_commonLevel_eq C ghost U i j]
      exact fixedSidePair i j
    · exact hs i j
    · rw [Marked.meetLevel_commV3 clock,Marked.meetLevel_commV3 nextClock]
      exact hs j i
    · let _ := ghost_addresses_subsingleton d
      have he : i = j := Subsingleton.elim _ _
      subst j
      simp only [meetLevel,observationCommonLevel_self]
      exact (X a).history.original.schedule.2.1.trans (X b).history.original.schedule.2.1.symm
  · intro n hn
    obtain ⟨s,he⟩ := sideDepth_has_label C U u n hn
    have hf := fixedSideAgainstArm s
    unfold meetLevel at hf
    rw [he] at hf
    exact hf

theorem singleForkChartEntrance_transport (g : AllGeometry choices) (nonempty : J.occupied.Nonempty)
    {a : SingleForkExterior} (ha : a ∈ singleForkScheduledClockCell J w v)
    (unique : let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v a)
      ∀ i, X.history.skeleton.level i = a.val → i = X.history.testedVertex (X.original 0,X.original 1))
    {d : ℕ} (C : NativeCut d (singleForkChartTree J).depth)
    (U : FiniteTerminalGenealogy d) (h : (singleForkChartTree J).tree = C.plug U)
    (u : SpinAddress U) (hPath : (observedLabels (singleForkChartTree J) C U h)
      (singleForkChartRoles J 0) = C.suffixLeaf U u)
    (hSide : let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v a)
      let e := observedLabels (singleForkChartTree J) C U h
      ∀ s : C.SideLabel, pairMeet X.history.original (e.symm (C.sideLeaf U s),X.original 0) < a.val)
    (hClock : ∀ z ∈ singleForkScheduledClockCell J w v, singleForkChartClock J w v z d = z.val) :
    ∃ (c : ℕ) (B : NativeCut c (singleForkChartTree J).depth) (P : UnaryTail d c),
      C = B.withTail P ∧ (singleForkChartTree J).tree = B.plug (P.plug U) ∧
      ∀ (q : SingleForkExterior) (_hq : q ∈ singleForkScheduledClockCell J w v)
        (r : SingleForkExterior) (_hr : r ∈ singleForkScheduledClockCell J w v),
        q.val ≤ r.val →
        let κ : Kernel (B.State D.N) (B.State D.N) := Kernel.id ∥ₖ rowFieldEndpointV3 (physicalRow D) q.val r.val
        IsMarkovKernel κ ∧ chartEntranceLaw B P U (physicalRow D) (singleForkChartClock J w v r) =
          κ ∘ₘ chartEntranceLaw B P U (physicalRow D) (singleForkChartClock J w v q) := by
  let T := singleForkChartTree J
  let S (q : SingleForkExterior) := singleForkChartClock J w v q
  let X (q : SingleForkExterior) := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  have hPrepare : ∃ (c : ℕ) (B : NativeCut c T.depth) (P : UnaryTail d c),
      C = B.withTail P ∧ (c = T.depth ∨ c ∈ C.sideDepths) := by
    rcases C.exists_lastSide with ⟨P,hP⟩ | ⟨c,B,P,hP,hMem,_⟩
    · exact ⟨T.depth,.here,P,hP,Or.inl rfl⟩
    · exact ⟨c,B,P,hP,Or.inr hMem⟩
  obtain ⟨c,B,P,hC,hm⟩ := hPrepare
  have hTree : T.tree = B.plug (P.plug U) :=
    h.trans ((congrArg (fun C : NativeCut d T.depth => C.plug U) hC).trans (B.withTail_plug P U))
  have hStemTree : C.stem = B.stem := by
    change C.plug (finiteCascadeLinearTerminalTree d) = B.plug (finiteCascadeLinearTerminalTree c)
    rw [hC,B.withTail_plug,unary_ghost_eq]
  let _ : Finite (SpinAddress B.stem) := spinAddress_finite B.stem
  let _ := Fintype.ofFinite (SpinAddress B.stem)
  let e := (Fintype.equivFin (SpinAddress B.stem)).symm
  obtain ⟨ghost⟩ := spinAddress_nonempty (finiteCascadeLinearTerminalTree c)
  refine ⟨c,B,P,hC,hTree,?_⟩
  intro q hq r hr hqr
  have hfixAt (z : SingleForkExterior) (hz : z ∈ singleForkScheduledClockCell J w v) :
      (∀ i j : SpinAddress B.stem, meetLevel (S a) i j = meetLevel (S z) i j) ∧ S a c = S z c := by
    obtain ⟨hm₁,hm₂⟩ := singleForkChartStem_contacts_fixed J w v g nonempty ha hz unique C U h u hPath hSide
    refine ⟨?_,?_⟩
    · have transport {A B : FiniteTerminalGenealogy T.depth} (e : A = B)
          (hs : ∀ i j : SpinAddress A, meetLevel (S a) i j = meetLevel (S z) i j) :
          ∀ i j : SpinAddress B, meetLevel (S a) i j = meetLevel (S z) i j := by
        subst B
        exact hs
      exact transport hStemTree hm₁
    · rcases hm with he | he
      · have h₁ : S a T.depth = 0 := (X a).history.original.schedule.2.2
        have h₂ : S z T.depth = 0 := (X z).history.original.schedule.2.2
        exact he.symm ▸ h₁.trans h₂.symm
      · exact hm₂ c he
  obtain ⟨hqa,hqc⟩ := hfixAt q hq
  obtain ⟨hra,hrc⟩ := hfixAt r hr
  have hq' : S q d = q.val := hClock q hq
  have hr' : S r d = r.val := hClock r hr
  have hkd : S q d ≤ S r d := by
    rw [hq',hr']
    exact hqr
  have hLaw := chartEntranceLaw_transport B P U R hR (S q) (S r)
    (X q).history.original.schedule.1 (X r).history.original.schedule.1
    (X q).history.original.schedule.2.1 (X r).history.original.schedule.2.1
    (X q).history.original.schedule.2.2 (X r).history.original.schedule.2.2
    e ghost (hqc.symm.trans hrc) (fun i j => (hqa (e i) (e j)).symm.trans (hra (e i) (e j))) hkd
  dsimp only at hLaw
  rw [hq',hr'] at hLaw
  exact hLaw

end SKUpper.Route
