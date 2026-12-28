module
public import SKUpper.Assemblies.III.RouteSingleForkNativeChartTransport
public import SKUpper.Assemblies.III.RouteSingleForkNativeChartReadout
import all SKUpper.Assemblies.III.RouteSingleForkNativeChartTransport
import all SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
import all SKUpper.Assemblies.III.RouteSingleForkNativeCut
import all SKUpper.MarkedAdapters.NativeThermalPrefixV3
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal ProbabilityTheory

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false

namespace UnaryTail

theorem labels_commonLevel {d c : ℕ} (P : UnaryTail d c) (U : FiniteTerminalGenealogy d)
    (i j : SpinAddress U) :
    observationCommonLevel (P.plug U) (P.labels U i) (P.labels U j) =
      observationCommonLevel U i j := by
  induction P with
  | here => rfl
  | advance P ih => exact ih

end UnaryTail

namespace NativeCut

open private originalTree_eq_cut from SKUpper.Assemblies.III.RouteSingleForkNativeCut
open private sideDepth_has_label from SKUpper.Assemblies.III.RouteSingleForkNativeChartTransport
open private observationCommonLevel_le_depthV3 from SKUpper.MarkedAdapters.NativeThermalPrefixV3

@[expose] def tailLabels {d c j k : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (e : Fin k ≃ SpinAddress (B.plug (P.plug U))) :
    B.SideLabel ⊕ SpinAddress U ≃ Fin k :=
  (Equiv.sumCongr (Equiv.refl _) (P.labels U)).trans ((B.labelEquiv (P.plug U)).trans e.symm)

theorem tailNamedSpins_tailLabels {m d c j k : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (e : Fin k ≃ SpinAddress (B.plug (P.plug U)))
    (z : B.State m × (SpinAddress U → Configuration m)) (i : B.SideLabel ⊕ SpinAddress U) :
    B.tailNamedSpins P U e z (B.tailLabels P U e i) = Sum.elim z.1.1 z.2 i := by
  rcases i with i | i
  · change Sum.elim z.1.1 (z.2 ∘ (P.labels U).symm)
      (B.classify (P.plug U) (e (e.symm (B.sideLeaf (P.plug U) i)))) = _
    rw [Equiv.apply_symm_apply,B.classify_sideLeaf]
    rfl
  · change Sum.elim z.1.1 (z.2 ∘ (P.labels U).symm)
      (B.classify (P.plug U) (e (e.symm (B.suffixLeaf (P.plug U) (P.labels U i))))) = _
    rw [Equiv.apply_symm_apply,B.classify_suffixLeaf]
    exact congrArg z.2 ((P.labels U).symm_apply_apply i)

private theorem withTail_here_noSide {d c : ℕ} (P : UnaryTail d c) :
    ((NativeCut.here : NativeCut c c).withTail P).sideDepths = [] := by
  induction P with
  | here => rfl
  | advance P ih => exact ih

theorem sideDepths_withTail {d c j : ℕ} (B : NativeCut c j) (P : UnaryTail d c) :
    (B.withTail P).sideDepths = B.sideDepths := by
  induction B with
  | here => exact withTail_here_noSide P
  | advance B ih => exact ih
  | left B T ih => exact congrArg (List.cons _) ih
  | right T B ih => exact congrArg (List.cons _) ih

private theorem withTail_suffixLeaf_heq {d c j : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (u : SpinAddress U) :
    HEq ((B.withTail P).suffixLeaf U u) (B.suffixLeaf (P.plug U) (P.labels U u)) := by
  have inl_heq {A B C : Type} (h : A = B) {a : A} {b : B} (e : HEq a b) :
      HEq (Sum.inl (β := C) a) (Sum.inl (β := C) b) := by
    subst B
    exact heq_of_eq (congrArg Sum.inl (eq_of_heq e))
  have inr_heq {A B C : Type} (h : A = B) {a : A} {b : B} (e : HEq a b) :
      HEq (Sum.inr (α := C) a) (Sum.inr (α := C) b) := by
    subst B
    exact heq_of_eq (congrArg Sum.inr (eq_of_heq e))
  induction B with
  | here =>
    induction P with
    | here => rfl
    | advance P ih => exact ih
  | advance B ih => exact ih
  | left B T ih => exact inl_heq (C := SpinAddress T) (congrArg SpinAddress (B.withTail_plug P U)) ih
  | right T B ih => exact inr_heq (C := SpinAddress T) (congrArg SpinAddress (B.withTail_plug P U)) ih

theorem tailLabels_keeps_suffix {k d c : ℕ} (G : OriginalTree k)
    (C : NativeCut d G.depth) (B : NativeCut c G.depth) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (hC : C = B.withTail P) (h : G.tree = C.plug U)
    (hT : G.tree = B.plug (P.plug U)) (u : SpinAddress U) :
    B.tailLabels P U (observedLabels G B (P.plug U) hT) (Sum.inr u) =
      (observedLabels G C U h).symm (C.suffixLeaf U u) := by
  subst C
  let e := observedLabels G (B.withTail P) U h
  let e' := observedLabels G B (P.plug U) hT
  let j := e.symm ((B.withTail P).suffixLeaf U u)
  have ha : HEq (e' j) (G.labels j) := by
    change HEq (cast (congrArg SpinAddress hT) (G.labels j)) (G.labels j)
    exact cast_heq _ _
  have hb : HEq (G.labels j) (e j) := by
    change HEq (G.labels j) (cast (congrArg SpinAddress h) (G.labels j))
    exact (cast_heq _ _).symm
  have he : e j = (B.withTail P).suffixLeaf U u := e.apply_symm_apply _
  have hj : e' j = B.suffixLeaf (P.plug U) (P.labels U u) :=
    eq_of_heq (ha.trans (hb.trans ((heq_of_eq he).trans (B.withTail_suffixLeaf_heq P U u))))
  change e'.symm (B.suffixLeaf (P.plug U) (P.labels U u)) = j
  rw [← hj,Equiv.symm_apply_apply]

private theorem pairMeet_observedLabels {k d : ℕ} (G : OriginalTree k)
    (C : NativeCut d G.depth) (U : FiniteTerminalGenealogy d) (h : G.tree = C.plug U)
    (i j : SpinAddress (C.plug U)) :
    let e := observedLabels G C U h
    pairMeet G (e.symm i,e.symm j) = meetLevel G.level i j := by
  intro e
  let a := e.symm i
  let b := e.symm j
  let J : OriginalTree k := ⟨G.depth,C.plug U,G.level,G.schedule,e⟩
  have hG : G = J := originalTree_eq_cut G C U h
  calc
    pairMeet G (a,b) = pairMeet J (a,b) := congrArg (fun H => pairMeet H (a,b)) hG
    _ = _ := by
      change meetLevel G.level (e (e.symm i)) (e (e.symm j)) = _
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem tailLabels_suffix_contact {k d c : ℕ} (G : OriginalTree k)
    (B : NativeCut c G.depth) (P : UnaryTail d c) (U : FiniteTerminalGenealogy d)
    (h : G.tree = B.plug (P.plug U)) (i j : SpinAddress U) :
    let e := observedLabels G B (P.plug U) h
    pairMeet G (B.tailLabels P U e (Sum.inr i),B.tailLabels P U e (Sum.inr j)) =
      meetLevel G.level i j := by
  intro e
  let V := P.plug U
  change pairMeet G (e.symm (B.suffixLeaf V (P.labels U i)),e.symm (B.suffixLeaf V (P.labels U j))) = _
  rw [pairMeet_observedLabels G B V h]
  simp only [meetLevel,B.suffixLeaf_commonDepth]
  exact congrArg G.level (P.labels_commonLevel U i j)

theorem tailLabels_continuesAtFork {d c : ℕ} {H : HistoryTree 2}
    (X : ConnectedSummand H) (q : Level) (C : NativeCut d X.history.original.depth)
    (B : NativeCut c X.history.original.depth) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (hC : C = B.withTail P)
    (h : X.history.original.tree = C.plug U) (hT : X.history.original.tree = B.plug (P.plug U))
    (u : SpinAddress U)
    (hPath : (observedLabels X.history.original C U h) (X.original 0) = C.suffixLeaf U u)
    (hClock : X.history.original.level d = q)
    (hSide : ∀ s : C.SideLabel, pairMeet X.history.original
      ((observedLabels X.history.original C U h).symm (C.sideLeaf U s),X.original 0) < q) :
    let e := observedLabels X.history.original B (P.plug U) hT
    (∀ s, ¬ continuesAtOriginalFork X q (B.tailLabels P U e (Sum.inl s))) ∧
      ∀ i, continuesAtOriginalFork X q (B.tailLabels P U e (Sum.inr i)) := by
  intro e
  let G := X.history.original
  let V := P.plug U
  let f := observedLabels G C U h
  have hOld : B.tailLabels P U e (Sum.inr u) = X.original 0 := by
    rw [tailLabels_keeps_suffix G C B P U hC h hT u,← hPath,Equiv.symm_apply_apply]
  have hDepth (n : ℕ) (hn : n ∈ C.sideDepths) : G.level n < q := by
    obtain ⟨s,hs⟩ := sideDepth_has_label C U u n hn
    have hh := hSide s
    rw [← show f.symm (C.suffixLeaf U u) = X.original 0 by rw [← hPath,Equiv.symm_apply_apply]] at hh
    change pairMeet G (f.symm (C.sideLeaf U s),f.symm (C.suffixLeaf U u)) < _ at hh
    rw [pairMeet_observedLabels G C U h] at hh
    simpa only [meetLevel,hs] using hh
  constructor
  · intro s hCont
    have hh : q ≤ pairMeet G (B.tailLabels P U e (Sum.inl s),X.original 0) := hCont
    rw [← hOld] at hh
    change q ≤ pairMeet G (e.symm (B.sideLeaf V s),e.symm (B.suffixLeaf V (P.labels U u))) at hh
    rw [pairMeet_observedLabels G B V hT] at hh
    unfold meetLevel at hh
    have hm := B.sideLeaf_commonDepth V s (P.labels U u)
    have hm' : observationCommonLevel (B.plug V) (B.sideLeaf V s)
      (B.suffixLeaf V (P.labels U u)) ∈ C.sideDepths := by
      rw [hC,B.sideDepths_withTail]
      exact hm
    exact (hDepth _ hm').not_ge hh
  · intro i
    change q ≤ pairMeet G (B.tailLabels P U e (Sum.inr i),X.original 0)
    rw [← hOld,B.tailLabels_suffix_contact G P U hT,← hClock]
    exact G.schedule.1 (observationCommonLevel_le_depthV3 U i u)

@[expose] def hostedLabel {S : Type} {d c : ℕ} {clock : ℕ → Level}
    {U : FiniteTerminalGenealogy d} {V : FiniteTerminalGenealogy c} (A : ClockChild clock U V) :
    S ⊕ SpinAddress V → S ⊕ SpinAddress U :=
  Sum.map id A.label

theorem exists_pair_host {S : Type} {d : ℕ} {clock : ℕ → Level}
    (U : FiniteTerminalGenealogy d) (hc : Antitone clock)
    (p q : S ⊕ SpinAddress U) (w : SpinAddress U) (hw : p = Sum.inr w ∨ q = Sum.inr w)
    (hp : ∀ i j : SpinAddress U, p = Sum.inr i → q = Sum.inr j → clock d < meetLevel clock i j) :
    ∃ (c : ℕ) (V : FiniteTerminalGenealogy c) (A : ClockChild clock U V)
      (r s : S ⊕ SpinAddress V) (i : SpinAddress V),
      hostedLabel A r = p ∧ hostedLabel A s = q ∧ A.label i = w := by
  rcases hw with hpw | hqw
  · subst p
    rcases q with q | q
    · obtain ⟨c,V,A,i,hi⟩ := ClockChild.exists_for_label U hc w
      exact ⟨c,V,A,Sum.inr i,Sum.inl q,i,congrArg Sum.inr hi,rfl,hi⟩
    · obtain ⟨c,V,A,i,j,hi,hj⟩ := ClockChild.exists_for_pair U hc w q (hp w q rfl rfl)
      exact ⟨c,V,A,Sum.inr i,Sum.inr j,i,congrArg Sum.inr hi,congrArg Sum.inr hj,hi⟩
  · subst q
    rcases p with p | p
    · obtain ⟨c,V,A,i,hi⟩ := ClockChild.exists_for_label U hc w
      exact ⟨c,V,A,Sum.inl p,Sum.inr i,i,rfl,congrArg Sum.inr hi,hi⟩
    · obtain ⟨c,V,A,i,j,hi,hj⟩ := ClockChild.exists_for_pair U hc p w (hp p w rfl rfl)
      exact ⟨c,V,A,Sum.inr i,Sum.inr j,j,congrArg Sum.inr hi,congrArg Sum.inr hj,hj⟩

@[expose] def hostedDefect {S : Type} {c : ℕ} {V : FiniteTerminalGenealogy c}
    (D : Trial) (z : Level) (ij : (S ⊕ SpinAddress V) × (S ⊕ SpinAddress V))
    (y : (S → Configuration D.N) × (SpinAddress V → Configuration D.N)) : ℝ :=
  RouteSingleForkPhysicalState.defect D z
    (Sum.elim y.1 y.2 ij.1,Sum.elim y.1 y.2 ij.2)

theorem hostedDefect_measurable {S : Type} {c : ℕ} {V : FiniteTerminalGenealogy c}
    (D : Trial) (z : Level) (ij : (S ⊕ SpinAddress V) × (S ⊕ SpinAddress V)) :
    Measurable (hostedDefect D z ij) := by
  have h (i : S ⊕ SpinAddress V) :
      Measurable (fun y : (S → Configuration D.N) × (SpinAddress V → Configuration D.N) =>
        Sum.elim y.1 y.2 i) := by
    rcases i with i | i
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd
  exact (measurable_of_finite (RouteSingleForkPhysicalState.defect D z)).comp
    ((h ij.1).prodMk (h ij.2))

theorem hostedDefect_abs_le {S : Type} {c : ℕ} {V : FiniteTerminalGenealogy c}
    (D : Trial) (z : Level) (ij : (S ⊕ SpinAddress V) × (S ⊕ SpinAddress V))
    (y : (S → Configuration D.N) × (SpinAddress V → Configuration D.N)) :
    |hostedDefect D z ij y| ≤ 2 :=
  RouteSingleForkPhysicalState.defect_abs_le D z _

theorem tailNamedSpins_hostedDefect {k d c a : ℕ} (D : Trial)
    (G : OriginalTree k) (B : NativeCut c G.depth) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (V : FiniteTerminalGenealogy a)
    (h : G.tree = B.plug (P.plug U)) {clock : ℕ → Level} (A : ClockChild clock U V)
    (ij : (B.SideLabel ⊕ SpinAddress V) × (B.SideLabel ⊕ SpinAddress V))
    (ab : Fin k × Fin k)
    (hn : let e := observedLabels G B (P.plug U) h
      Prod.map (B.tailLabels P U e ∘ hostedLabel A) (B.tailLabels P U e ∘ hostedLabel A) ij = ab)
    (y : B.State D.N × (SpinAddress U → Configuration D.N)) :
    physicalRawPair D G ab (B.tailNamedSpins P U (observedLabels G B (P.plug U) h) y) =
      hostedDefect D (pairMeet G ab) ij (y.1.1,y.2 ∘ A.label) := by
  let e := observedLabels G B (P.plug U) h
  have hFirst : B.tailLabels P U e (hostedLabel A ij.1) = ab.1 := congrArg Prod.fst hn
  have hSecond : B.tailLabels P U e (hostedLabel A ij.2) = ab.2 := congrArg Prod.snd hn
  have eq (i : B.SideLabel ⊕ SpinAddress V) :
      B.tailNamedSpins P U e y (B.tailLabels P U e (hostedLabel A i)) =
        Sum.elim y.1.1 (y.2 ∘ A.label) i := by
    rw [B.tailNamedSpins_tailLabels]
    cases i <;> rfl
  unfold physicalRawPair hostedDefect RouteSingleForkPhysicalState.defect
  rw [← hFirst,← hSecond,eq,eq]

end NativeCut
end SKUpper.Route
