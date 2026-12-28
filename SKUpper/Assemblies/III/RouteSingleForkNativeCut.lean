module
public import SKUpper.Marked.ContinuationGraft
public import SKUpper.Marked.ContinuationProtected
public import SKUpper.MarkedAdapters.RowLawsV3
public import SKUpper.MarkedAdapters.NativeCanonicalGraftFieldsV4
public import SKUpper.Assemblies.III.RouteSingleForkPhysicalState
import all SKUpper.Assemblies.III.RouteSingleForkPhysicalState
import all SKUpper.MarkedAdapters.NativeThermalPrefixV3
import all SKUpper.MarkedAdapters.NativeCanonicalGraftFieldsV4
import all SKUpper.W.K_S_OriginalMarginalStatement_1_cc0c8ed62e5e.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy FiniteObservationPruning
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

namespace SKUpper.Route

inductive NativeCut (d : ℕ) : ℕ → Type
  | here : NativeCut d d
  | advance {j : ℕ} : NativeCut d j → NativeCut d (j+1)
  | left {j : ℕ} : NativeCut d j → FiniteTerminalGenealogy j → NativeCut d j
  | right {j : ℕ} : FiniteTerminalGenealogy j → NativeCut d j → NativeCut d j

namespace NativeCut

@[expose] def plug {d : ℕ} : {j : ℕ} → NativeCut d j → FiniteTerminalGenealogy d →
    FiniteTerminalGenealogy j
  | _, .here, U => U
  | _, .advance C, U => .advance (C.plug U)
  | _, .left C T, U => .fork (C.plug U) T
  | _, .right T C, U => .fork T (C.plug U)

@[expose] def vertex {d : ℕ} : {j : ℕ} → (C : NativeCut d j) →
    (U : FiniteTerminalGenealogy d) → FiniteCascadeRecordVertex (C.plug U)
  | _, .here, U => .root U
  | _, .advance C, U => .child (C.vertex U)
  | _, .left C _, U => .left (C.vertex U)
  | _, .right _ C, U => .right (C.vertex U)

theorem vertex_depth {d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d) :
    (C.vertex U).depth = d := by
  induction C <;> simp_all only [vertex,FiniteCascadeRecordVertex.depth]

@[expose] def SideLabel {d : ℕ} : {j : ℕ} → NativeCut d j → Type
  | _, .here => Empty
  | _, .advance C => C.SideLabel
  | _, .left C T => C.SideLabel ⊕ SpinAddress T
  | _, .right T C => SpinAddress T ⊕ C.SideLabel

abbrev SideSpins (m : ℕ) {d j : ℕ} (C : NativeCut d j) := C.SideLabel → Configuration m

abbrev State (m : ℕ) {d j : ℕ} (C : NativeCut d j) := C.SideSpins m × RowEntrance m

@[expose] def sideSpins {m d : ℕ} : {j : ℕ} → (C : NativeCut d j) →
    (U : FiniteTerminalGenealogy d) → RowRecords m (C.plug U) → C.SideSpins m
  | _, .here, _, _ => fun i => i.elim
  | _, .advance C, U, r => C.sideSpins U r.2
  | _, .left C _, U, r => Sum.elim (C.sideSpins U r.1) (fun i => spinAt i r.2)
  | _, .right _ C, U, r => Sum.elim (fun i => spinAt i r.1) (C.sideSpins U r.2)

theorem sideSpins_measurable {m d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d) :
    Measurable (C.sideSpins (m := m) U) := by
  induction C with
  | here => exact Measurable.of_eval fun i => i.elim
  | advance C ih => exact ih.comp measurable_snd
  | left C T ih =>
    apply Measurable.of_eval
    intro i
    rcases i with i | i
    · exact ((measurable_pi_apply i).comp ih).comp measurable_fst
    · exact (measurable_observationLeafSpin T i).comp measurable_snd
  | right T C ih =>
    apply Measurable.of_eval
    intro i
    rcases i with i | i
    · exact (measurable_observationLeafSpin T i).comp measurable_fst
    · exact ((measurable_pi_apply i).comp ih).comp measurable_snd

@[expose] def suffix {m d : ℕ} : {j : ℕ} → (C : NativeCut d j) →
    (U : FiniteTerminalGenealogy d) → RowRecords m (C.plug U) → RowRecords m U
  | _, .here, _, r => r
  | _, .advance C, U, r => C.suffix U r.2
  | _, .left C _, U, r => C.suffix U r.1
  | _, .right _ C, U, r => C.suffix U r.2

theorem suffix_measurable {m d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d) :
    Measurable (C.suffix (m := m) U) := by
  induction C
  · exact measurable_id
  · exact (by assumption : Measurable _).comp measurable_snd
  · exact (by assumption : Measurable _).comp measurable_fst
  · exact (by assumption : Measurable _).comp measurable_snd

@[expose] def stateRead {m d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (R : CascadeRow m) (clock : ℕ → Level) (x : RowEntrance m × RowRecords m (C.plug U)) :
    C.State m :=
  (C.sideSpins U x.2,rowVertexEntrance R clock (C.vertex U) x)

theorem stateRead_measurable {m d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (R : CascadeRow m) (clock : ℕ → Level) : Measurable (C.stateRead U R clock) :=
  ((C.sideSpins_measurable U).comp measurable_snd).prodMk
    (measurable_rowVertexEntrance R clock (C.vertex U))

@[expose] def rawRead {m d j : ℕ} {A : Type} (C : NativeCut d j)
    (U : FiniteTerminalGenealogy d) (R : CascadeRow m) (clock : ℕ → Level)
    (observe : RowRecords m U → A) (x : Marked.RawSample m (C.plug U)) : C.State m × A :=
  (C.stateRead U R clock ((x.1,0),x.2),observe (C.suffix U x.2))

theorem rawRead_measurable {m d j : ℕ} {A : Type} [MeasurableSpace A] (C : NativeCut d j)
    (U : FiniteTerminalGenealogy d) (R : CascadeRow m) (clock : ℕ → Level)
    (observe : RowRecords m U → A) (h : Measurable observe) :
    Measurable (C.rawRead U R clock observe) :=
  ((C.stateRead_measurable U R clock).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).prodMk
    (h.comp ((C.suffix_measurable U).comp measurable_snd))

@[expose] def stem {d j : ℕ} (C : NativeCut d j) : FiniteTerminalGenealogy j :=
  C.plug (finiteCascadeLinearTerminalTree d)

@[expose] def stemRead {m d j : ℕ} (C : NativeCut d j) (R : CascadeRow m) (clock : ℕ → Level)
    (x : Marked.RawSample m C.stem) : C.State m :=
  C.stateRead (finiteCascadeLinearTerminalTree d) R clock ((x.1,0),x.2)

theorem stemRead_measurable {m d j : ℕ} (C : NativeCut d j) (R : CascadeRow m) (clock : ℕ → Level) :
    Measurable (C.stemRead R clock) :=
  (C.stateRead_measurable (finiteCascadeLinearTerminalTree d) R clock).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

def prunePlaceholder {d : ℕ} : {j : ℕ} → (C : NativeCut d j) →
    (U : (k : ℕ) → FiniteTerminalGenealogy k) →
    FiniteObservationPruning
      (finiteCascadeContinuationGraft U (C.vertex (finiteCascadeLinearTerminalTree d))) (C.plug (U d))
  | _, .here, U => .right _ (.refl (U d))
  | _, .advance C, U => .advance (C.prunePlaceholder U)
  | _, .left C T, U => .fork (C.prunePlaceholder U) (.refl T)
  | _, .right T C, U => .fork (.refl T) (C.prunePlaceholder U)

private theorem read_after_prune {m d j : ℕ} {A : Type} (C : NativeCut d j)
    (R : CascadeRow m) (clock : ℕ → Level)
    (U : (k : ℕ) → FiniteTerminalGenealogy k) (observe : (k : ℕ) → RowRecords m (U k) → A)
    (x : RowEntrance m)
    (r : RowRecords m (finiteCascadeContinuationGraft U (C.vertex (finiteCascadeLinearTerminalTree d)))) :
    let z := finiteCascadeContinuationExtract U observe (C.vertex (finiteCascadeLinearTerminalTree d)) r
    (C.stateRead (U d) R clock (x,project (C.prunePlaceholder U) r),
      observe d (C.suffix (U d) (project (C.prunePlaceholder U) r))) =
      (C.stateRead (finiteCascadeLinearTerminalTree d) R clock (x,z.1),z.2) := by
  induction C generalizing x with
  | here => rfl
  | advance C ih =>
    exact ih (advanceRowEntrance R _ _ (x,r.1)) r.2
  | left C T ih =>
    have h := ih x r.1
    change ((Sum.elim _ _,_),_) = ((Sum.elim _ _,_),_)
    have hx := congrArg (fun w : C.State m × A => w.1.2) h
    have hy := congrArg (fun w : C.State m × A => w.2) h
    refine Prod.ext (Prod.ext ?_ hx) hy
    funext i
    cases i with
    | inl i => exact congrFun (congrArg (fun w : C.State m × A => w.1.1) h) i
    | inr i => rfl
  | right T C ih =>
    have h := ih x r.2
    change ((Sum.elim _ _,_),_) = ((Sum.elim _ _,_),_)
    have hx := congrArg (fun w : C.State m × A => w.1.2) h
    have hy := congrArg (fun w : C.State m × A => w.2) h
    refine Prod.ext (Prod.ext ?_ hx) hy
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (congrArg (fun w : C.State m × A => w.1.1) h) i

open private map_compProd_comap from SKUpper.Assemblies.III.RouteSingleForkPhysicalState

theorem rawLaw_eq_compProd {m d j : ℕ} {A : Type} [MeasurableSpace A]
    (C : NativeCut d j) (R : CascadeRow m) (hR : AdmissibleRow R)
    (clock : ℕ → Level) (h0 : clock 0 = 1) (hclock : Antitone clock) (hj : clock j = 0)
    (U : (k : ℕ) → FiniteTerminalGenealogy k) (observe : (k : ℕ) → RowRecords m (U k) → A)
    (hObserve : ∀ k, Measurable (observe k)) :
    let S := C.SideSpins m
    let edge := rowScheduleKernel R clock
    let K := (rowRecordKernel R clock edge (U d)).map (observe d)
    (rawLaw R clock (C.plug (U d))).map (C.rawRead (U d) R clock (observe d)) =
      (rawLaw R clock C.stem).map (C.stemRead R clock) ⊗ₘ Kernel.prodMkLeft S K := by
  intro S edge K
  let row := Marked.normalizedRowLawsV3.1 m R hR
  let _ : IsProbabilityMeasure (rowRoot R) := row.1
  let _ : IsProbabilityMeasure (rawLaw R clock C.stem) :=
    row.2.2.2.2.2.2.2 j clock C.stem h0 hclock hj
  let ghost := finiteCascadeLinearTerminalTree d
  let v := C.vertex ghost
  let P := C.prunePlaceholder U
  let Aug := finiteCascadeContinuationGraft U v
  let init := fun (z : Marked.RawSample m C.stem) => ((z.1,(0 : Fin m → ℝ)),z.2)
  have hInit : Measurable init := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  let readStem := C.stemRead R clock
  let actual := C.rawRead (U d) R clock (observe d)
  have hp := C.stemRead_measurable R clock
  have ha := C.rawRead_measurable (U d) R clock (observe d) (hObserve d)
  let take := Prod.map (id : Couplings m → Couplings m)
    (project (E := VectorBrownianSample m) (S := Configuration m) P)
  have ht : Measurable take := measurable_id.prodMap (measurable_project P)
  let a : Marked.RecordAppend m C.stem A := ⟨v,U,observe,hObserve⟩
  let readGrafted := a.read
  have he := a.measurable_read
  have hRead : actual ∘ take = (Prod.map readStem id) ∘ readGrafted := by
    funext z
    exact read_after_prune C R clock U observe (z.1,0) z.2
  have hM := row.2.2.2.1
  have hPrune := SKUpper.rawLaw_pruning R clock (fun T => (hM _ _ T).1)
    (fun T => (hM _ _ T).2 h0 hclock) P
  have hMarkov := Subdivision.rowScheduleKernel_markov_admissible R hR clock hclock
  have hEdge := Subdivision.rowScheduleKernel_apply_admissible R hR clock
  let _ : IsMarkovKernel (rowRecordKernel R clock edge (U d)) := rowRecordKernel_markov R clock edge hMarkov _
  let _ : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ (hObserve _)
  have hLaw := rawLaw_graft_eq_compProd R clock edge hMarkov hEdge U observe hObserve v
  change (rawLaw R clock Aug).map readGrafted =
    rawLaw R clock C.stem ⊗ₘ (rowGraftKernel R clock edge U observe v).comap init hInit at hLaw
  have hKernel : (rowGraftKernel R clock edge U observe v).comap init hInit =
      (Kernel.prodMkLeft S K).comap readStem hp := by
    ext z : 1
    rw [Kernel.comap_apply,Kernel.comap_apply,Kernel.prodMkLeft_apply,rowGraftKernel,Kernel.comap_apply]
    have depth : v.depth = d := C.vertex_depth ghost
    change ((rowRecordKernel R clock edge (U v.depth)).map (observe v.depth))
      (rowVertexEntrance R clock v (init z)) = K ((readStem z).2)
    rw [depth]
    rfl
  have hpLaw : (rawLaw R clock Aug).map take = rawLaw R clock (C.plug (U d)) := hPrune
  change (rawLaw R clock (C.plug (U d))).map actual =
    (rawLaw R clock C.stem).map readStem ⊗ₘ Kernel.prodMkLeft S K
  rw [← hpLaw, Measure.map_map ha ht,hRead,← Measure.map_map (hp.prodMap measurable_id) he,
    hLaw,hKernel,map_compProd_comap _ _ readStem hp]

@[expose] def sideLeaf {d : ℕ} : {j : ℕ} → (C : NativeCut d j) →
    (U : FiniteTerminalGenealogy d) → C.SideLabel → SpinAddress (C.plug U)
  | _, .here, _ => Empty.elim
  | _, .advance C, U => C.sideLeaf U
  | _, .left C _, U => Sum.elim (fun i => Sum.inl (C.sideLeaf U i)) Sum.inr
  | _, .right _ C, U => Sum.elim Sum.inl (fun i => Sum.inr (C.sideLeaf U i))

@[expose] def suffixLeaf {d : ℕ} : {j : ℕ} → (C : NativeCut d j) →
    (U : FiniteTerminalGenealogy d) → SpinAddress U → SpinAddress (C.plug U)
  | _, .here, _, i => i
  | _, .advance C, U, i => C.suffixLeaf U i
  | _, .left C _, U, i => .inl (C.suffixLeaf U i)
  | _, .right _ C, U, i => .inr (C.suffixLeaf U i)

theorem spinAt_sideLeaf {m d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (i : C.SideLabel) (r : RowRecords m (C.plug U)) :
    spinAt (C.sideLeaf U i) r = C.sideSpins U r i := by
  induction C with
  | here => exact i.elim
  | advance C ih => exact ih i r.2
  | left C T ih =>
    rcases i with i | i
    · exact ih i r.1
    · rfl
  | right T C ih =>
    rcases i with i | i
    · rfl
    · exact ih i r.2

theorem spinAt_suffixLeaf {m d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (i : SpinAddress U) (r : RowRecords m (C.plug U)) :
    spinAt (C.suffixLeaf U i) r = spinAt i (C.suffix U r) := by
  induction C with
  | here => rfl
  | advance C ih => exact ih r.2
  | left C T ih => exact ih r.1
  | right T C ih => exact ih r.2

@[expose] def classify {d : ℕ} : {j : ℕ} → (C : NativeCut d j) →
    (U : FiniteTerminalGenealogy d) → SpinAddress (C.plug U) → C.SideLabel ⊕ SpinAddress U
  | _, .here, _ => Sum.inr
  | _, .advance C, U => C.classify U
  | _, .left C _, U => Sum.elim
      (fun i => Sum.elim (fun t => Sum.inl (Sum.inl t)) Sum.inr (C.classify U i))
      (fun i => Sum.inl (Sum.inr i))
  | _, .right _ C, U => Sum.elim
      (fun i => Sum.inl (Sum.inl i))
      (fun i => Sum.elim (fun t => Sum.inl (Sum.inr t)) Sum.inr (C.classify U i))

theorem join_classify {d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (i : SpinAddress (C.plug U)) :
    Sum.elim (C.sideLeaf U) (C.suffixLeaf U) (C.classify U i) = i := by
  induction C with
  | here => rfl
  | advance C ih => exact ih i
  | left C T ih =>
    rcases i with i | i
    · have h := ih i
      cases hc : C.classify U i with
      | inl s =>
        rw [hc] at h
        simp only [classify,sideLeaf,suffixLeaf,Sum.elim_inl,hc]
        change Sum.inl (C.sideLeaf U s) = Sum.inl i
        exact congrArg (Sum.inl (β := SpinAddress T)) h
      | inr s =>
        rw [hc] at h
        simp only [classify,sideLeaf,suffixLeaf,Sum.elim_inl,Sum.elim_inr,hc]
        change Sum.inl (C.suffixLeaf U s) = Sum.inl i
        exact congrArg (Sum.inl (β := SpinAddress T)) h
    · rfl
  | right T C ih =>
    rcases i with i | i
    · rfl
    · have h := ih i
      cases hc : C.classify U i with
      | inl s =>
        rw [hc] at h
        simp only [classify,sideLeaf,suffixLeaf,Sum.elim_inl,Sum.elim_inr,hc]
        change Sum.inr (C.sideLeaf U s) = Sum.inr i
        exact congrArg (Sum.inr (α := SpinAddress T)) h
      | inr s =>
        rw [hc] at h
        simp only [classify,sideLeaf,suffixLeaf,Sum.elim_inr,hc]
        change Sum.inr (C.suffixLeaf U s) = Sum.inr i
        exact congrArg (Sum.inr (α := SpinAddress T)) h

theorem classify_sideLeaf {d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (i : C.SideLabel) : C.classify U (C.sideLeaf U i) = .inl i := by
  induction C with
  | here => exact i.elim
  | advance C ih => exact ih i
  | left C T ih =>
    rcases i with i | i
    · change Sum.elim (fun t => Sum.inl (Sum.inl t)) Sum.inr (C.classify U (C.sideLeaf U i)) = _
      rw [ih]
      rfl
    · rfl
  | right T C ih =>
    rcases i with i | i
    · rfl
    · change Sum.elim (fun t => Sum.inl (Sum.inr t)) Sum.inr (C.classify U (C.sideLeaf U i)) = _
      rw [ih]
      rfl

theorem classify_suffixLeaf {d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (i : SpinAddress U) : C.classify U (C.suffixLeaf U i) = .inr i := by
  induction C with
  | here => rfl
  | advance C ih => exact ih
  | left C T ih =>
    change Sum.elim (fun t => Sum.inl (Sum.inl t)) Sum.inr (C.classify U (C.suffixLeaf U i)) = _
    rw [ih]
    rfl
  | right T C ih =>
    change Sum.elim (fun t => Sum.inl (Sum.inr t)) Sum.inr (C.classify U (C.suffixLeaf U i)) = _
    rw [ih]
    rfl

@[expose] def labelEquiv {d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d) :
    C.SideLabel ⊕ SpinAddress U ≃ SpinAddress (C.plug U) where
  toFun := Sum.elim (C.sideLeaf U) (C.suffixLeaf U)
  invFun := C.classify U
  left_inv a := by
    cases a with
    | inl i => exact C.classify_sideLeaf U i
    | inr i => exact C.classify_suffixLeaf U i
  right_inv := C.join_classify U

theorem suffixLeaf_path {d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (i : SpinAddress U) : nativeVertexPath (C.vertex U) <+: terminalNode (C.plug U) (C.suffixLeaf U i) := by
  induction C with
  | here => exact List.nil_prefix
  | advance C ih =>
    simpa only [vertex,nativeVertexPath,suffixLeaf,plug,terminalNode,List.cons_prefix_cons,true_and] using ih
  | left C T ih =>
    simpa only [vertex,nativeVertexPath,suffixLeaf,plug,terminalNode,Sum.elim_inl,
      List.cons_prefix_cons,true_and] using ih
  | right T C ih =>
    simpa only [vertex,nativeVertexPath,suffixLeaf,plug,terminalNode,Sum.elim_inr,
      List.cons_prefix_cons,true_and] using ih

theorem fieldAlong_suffixLeaf {m d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (R : CascadeRow m) (clock : ℕ → Level) (hc : Antitone clock)
    (x : RowEntrance m) (r : RowRecords m (C.plug U)) (i : SpinAddress U) :
    fieldAlong R clock (C.plug U) (C.suffixLeaf U i) x.2 r (clock d) =
      (C.stateRead U R clock (x,r)).2.2 := by
  have h := Marked.fieldAlong_eq_nativeVertexEntranceV4 R clock hc (C.vertex U)
    (C.suffixLeaf U i) (C.suffixLeaf_path U i) (x,r)
  rw [C.vertex_depth U] at h
  exact h

@[expose] def sideDepths {d : ℕ} : {j : ℕ} → NativeCut d j → List ℕ
  | _, .here => []
  | _, .advance C => C.sideDepths
  | j, .left C _ => j :: C.sideDepths
  | j, .right _ C => j :: C.sideDepths

theorem sideLeaf_commonDepth {d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (s : C.SideLabel) (u : SpinAddress U) :
    observationCommonLevel (C.plug U) (C.sideLeaf U s) (C.suffixLeaf U u) ∈ C.sideDepths := by
  induction C with
  | here => exact s.elim
  | advance C ih => exact ih s
  | left C T ih =>
    rcases s with s | s
    · exact List.mem_cons_of_mem _ (ih s)
    · exact List.mem_cons_self
  | right T C ih =>
    rcases s with s | s
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih s)

theorem suffixLeaf_commonDepth {d j : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (a b : SpinAddress U) :
    observationCommonLevel (C.plug U) (C.suffixLeaf U a) (C.suffixLeaf U b) =
      observationCommonLevel U a b := by
  induction C <;> first | rfl | assumption

theorem exists_atDepth {j : ℕ} (T : FiniteTerminalGenealogy j)
    (a : SpinAddress T) (d : ℕ) (hd : d ≤ j) :
    ∃ (C : NativeCut d j) (U : FiniteTerminalGenealogy d) (u : SpinAddress U),
      T = C.plug U ∧ HEq a (C.suffixLeaf U u) ∧ ∀ n ∈ C.sideDepths, d < n ∧ n ≤ j := by
  induction T with
  | leaf =>
    have e : d = 0 := Nat.eq_zero_of_le_zero hd
    subst d
    exact ⟨.here,.leaf,a,rfl,HEq.rfl,by simp [sideDepths]⟩
  | @advance j T ih =>
    by_cases e : d = j+1
    · subst d
      exact ⟨.here,.advance T,a,rfl,HEq.rfl,by simp [sideDepths]⟩
    · obtain ⟨C,U,u,hT,hA,hSide⟩ := ih a (by omega)
      have h : FiniteTerminalGenealogy.advance T = (NativeCut.advance C).plug U :=
        congrArg FiniteTerminalGenealogy.advance hT
      exact ⟨.advance C,U,u,h,hA,fun n hn =>
        ⟨(hSide n hn).1,(hSide n hn).2.trans (Nat.le_succ j)⟩⟩
  | @fork j T V ihT ihV =>
    by_cases e : d = j
    · subst d
      exact ⟨.here,.fork T V,a,rfl,HEq.rfl,by simp [sideDepths]⟩
    · rcases a with a | a
      · obtain ⟨C,U,u,hT,hA,hSide⟩ := ihT a hd
        have h : FiniteTerminalGenealogy.fork T V = (NativeCut.left C V).plug U :=
          congrArg (fun T => FiniteTerminalGenealogy.fork T V) hT
        have ha : HEq (Sum.inl (β := SpinAddress V) a) ((NativeCut.left C V).suffixLeaf U u) := by
          subst T
          exact heq_of_eq (congrArg Sum.inl (eq_of_heq hA))
        refine ⟨.left C V,U,u,h,ha,?_⟩
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hn
        · exact ⟨lt_of_le_of_ne hd e,le_rfl⟩
        · exact hSide n hn
      · obtain ⟨C,U,u,hV,hA,hSide⟩ := ihV a hd
        have h : FiniteTerminalGenealogy.fork T V = (NativeCut.right T C).plug U :=
          congrArg (fun V => FiniteTerminalGenealogy.fork T V) hV
        have ha : HEq (Sum.inr (α := SpinAddress T) a) ((NativeCut.right T C).suffixLeaf U u) := by
          subst V
          exact heq_of_eq (congrArg Sum.inr (eq_of_heq hA))
        refine ⟨.right T C,U,u,h,ha,?_⟩
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hn
        · exact ⟨lt_of_le_of_ne hd e,le_rfl⟩
        · exact hSide n hn

open private observationCommonLevel_le_depthV3 from SKUpper.MarkedAdapters.NativeThermalPrefixV3

theorem exists_atMeet {j : ℕ} (T : FiniteTerminalGenealogy j) (clock : ℕ → Level)
    (hc : Antitone clock) (a b : SpinAddress T) (q : Level) (hq : meetLevel clock a b = q) :
    ∃ (d : ℕ) (C : NativeCut d j) (U : FiniteTerminalGenealogy d) (u : SpinAddress U),
      T = C.plug U ∧ HEq a (C.suffixLeaf U u) ∧ clock d = q ∧
        (∀ s : C.SideLabel, meetLevel clock (C.sideLeaf U s) (C.suffixLeaf U u) < q) ∧
        ∀ v : SpinAddress U, q ≤ meetLevel clock (C.suffixLeaf U v) (C.suffixLeaf U u) := by
  let D := (Finset.range (j+1)).filter fun n => clock n = q
  have hD : D.Nonempty := by
    refine ⟨observationCommonLevel T a b,?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (observationCommonLevel_le_depthV3 T a b)), hq⟩
  let d := D.max' hD
  have hd := Finset.mem_filter.mp (D.max'_mem hD)
  have hj : d ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hd.1)
  obtain ⟨C,U,u,hT,hA,hSide⟩ := exists_atDepth T a d hj
  refine ⟨d,C,U,u,hT,hA,hd.2,?_,?_⟩
  · intro s
    let n := observationCommonLevel (C.plug U) (C.sideLeaf U s) (C.suffixLeaf U u)
    obtain ⟨hlt,hle⟩ := hSide n (C.sideLeaf_commonDepth U s u)
    have hn : clock n ≠ q := by
      intro h
      exact hlt.not_ge (D.le_max' n (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),h⟩))
    have he : clock n ≤ q := (hc hlt.le).trans_eq hd.2
    exact lt_of_le_of_ne he hn
  · intro v
    change q ≤ clock (observationCommonLevel (C.plug U) (C.suffixLeaf U v) (C.suffixLeaf U u))
    rw [C.suffixLeaf_commonDepth U v u, ← hd.2]
    exact hc (observationCommonLevel_le_depthV3 U v u)

@[expose] def atDepthTree {d : ℕ} (U : FiniteTerminalGenealogy d) (n : ℕ) :
    FiniteTerminalGenealogy n :=
  if h : n = d then h.symm ▸ U else finiteCascadeLinearTerminalTree n

theorem atDepthTree_self {d : ℕ} (U : FiniteTerminalGenealogy d) : atDepthTree U d = U := by
  simp [atDepthTree]

@[expose] def atDepthRead {m d : ℕ} {A : Type} [Inhabited A]
    (U : FiniteTerminalGenealogy d) (f : RowRecords m U → A) (n : ℕ)
    (r : RowRecords m (atDepthTree U n)) : A :=
  if h : n = d then f (cast (by subst n; rw [atDepthTree_self]) r) else default

private theorem measurable_record_cast {m d : ℕ} {U V : FiniteTerminalGenealogy d}
    (e : U = V) : Measurable (cast (congrArg (RowRecords m) e)) := by
  subst V
  exact measurable_id

theorem atDepthRead_measurable {m d : ℕ} {A : Type} [MeasurableSpace A] [Inhabited A]
    (U : FiniteTerminalGenealogy d) (f : RowRecords m U → A) (hf : Measurable f) (n : ℕ) :
    Measurable (atDepthRead U f n) := by
  by_cases h : n = d
  · subst n
    unfold atDepthRead
    simp only [dite_true]
    exact hf.comp (measurable_record_cast (atDepthTree_self U))
  · unfold atDepthRead
    simp only [dite_eq_right h]
    exact measurable_const

private theorem rawLaw_eq_compProd_atDepthTree {m d j : ℕ} {A : Type}
    [MeasurableSpace A] [Inhabited A] (C : NativeCut d j)
    (R : CascadeRow m) (hR : AdmissibleRow R)
    (clock : ℕ → Level) (h0 : clock 0 = 1) (hc : Antitone clock) (hj : clock j = 0)
    (U : FiniteTerminalGenealogy d) (f : RowRecords m U → A) (hf : Measurable f) :
    (rawLaw R clock (C.plug U)).map (C.rawRead U R clock f) =
      (rawLaw R clock C.stem).map (C.stemRead R clock) ⊗ₘ
        Kernel.prodMkLeft (C.SideSpins m) ((rowRecordKernel R clock (rowScheduleKernel R clock) U).map f) := by
  have h := C.rawLaw_eq_compProd R hR clock h0 hc hj (atDepthTree U) (atDepthRead U f)
    (atDepthRead_measurable U f hf)
  have eqRead : atDepthRead U f d = fun r =>
      f (cast (congrArg (RowRecords m) (atDepthTree_self U)) r) := by
    funext r
    simp only [atDepthRead,dite_true]
  dsimp only at h
  rw [eqRead] at h
  have transfer (W : FiniteTerminalGenealogy d) (e : W = U)
      (h : (rawLaw R clock (C.plug W)).map
          (C.rawRead W R clock (fun r => f (cast (congrArg (RowRecords m) e) r))) =
        (rawLaw R clock C.stem).map (C.stemRead R clock) ⊗ₘ
          Kernel.prodMkLeft (C.SideSpins m)
            ((rowRecordKernel R clock (rowScheduleKernel R clock) W).map
              (fun r => f (cast (congrArg (RowRecords m) e) r)))) :
      (rawLaw R clock (C.plug U)).map (C.rawRead U R clock f) =
        (rawLaw R clock C.stem).map (C.stemRead R clock) ⊗ₘ
          Kernel.prodMkLeft (C.SideSpins m)
            ((rowRecordKernel R clock (rowScheduleKernel R clock) U).map f) := by
    subst W
    exact h
  exact transfer _ (atDepthTree_self U) h

@[expose] def terminalVector {m d : ℕ} (U : FiniteTerminalGenealogy d)
    (r : RowRecords m U) : SpinAddress U → Configuration m := fun u => spinAt u r

theorem terminalVector_measurable {m d : ℕ} (U : FiniteTerminalGenealogy d) :
    Measurable (terminalVector (m := m) U) :=
  Measurable.of_eval fun u => measurable_observationLeafSpin U u

@[expose] def terminalKernel {m d : ℕ} (R : CascadeRow m) (clock : ℕ → Level)
    (U : FiniteTerminalGenealogy d) : Kernel (RowEntrance m) (SpinAddress U → Configuration m) :=
  (rowRecordKernel R clock (rowScheduleKernel R clock) U).map (terminalVector U)

theorem terminalKernel_markov {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (clock : ℕ → Level) (hc : Antitone clock) (U : FiniteTerminalGenealogy d) :
    IsMarkovKernel (terminalKernel R clock U) := by
  let _ := Subdivision.rowRecordKernel_markov_admissible R hR clock hc U
  exact Kernel.IsMarkovKernel.map _ (terminalVector_measurable U)

@[expose] def observedRead {m d j k l : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (e : Fin k ≃ SpinAddress (C.plug U)) (slot : Fin l)
    (y : ObservedTreeSample m k l) : C.State m × (SpinAddress U → Configuration m) :=
  (((fun s => y.2.1 (e.symm (C.sideLeaf U s))), (y.1,y.2.2 slot)),
    fun u => y.2.1 (e.symm (C.suffixLeaf U u)))

theorem observedRead_measurable {m d j k l : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (e : Fin k ≃ SpinAddress (C.plug U)) (slot : Fin l) :
    Measurable (C.observedRead (m := m) U e slot) :=
  ((Measurable.of_eval fun s => (measurable_pi_apply (e.symm (C.sideLeaf U s))).comp
      measurable_snd.fst).prodMk
    (measurable_fst.prodMk ((measurable_pi_apply slot).comp measurable_snd.snd))).prodMk
    (Measurable.of_eval fun u => (measurable_pi_apply (e.symm (C.suffixLeaf U u))).comp
      measurable_snd.fst)

open private vertex_entrance_disorder from SKUpper.MarkedAdapters.NativeCanonicalGraftFieldsV4

theorem observedTreeLaw_eq_compProd {m d j k l : ℕ} (C : NativeCut d j)
    (U : FiniteTerminalGenealogy d) (R : CascadeRow m) (hR : AdmissibleRow R)
    (clock : ℕ → Level) (h0 : clock 0 = 1) (hc : Antitone clock) (hj : clock j = 0)
    (e : Fin k ≃ SpinAddress (C.plug U)) (path : Fin l → Fin k) (mark : Fin l → Level)
    (slot : Fin l) (u : SpinAddress U) (hpath : e (path slot) = C.suffixLeaf U u)
    (hmark : mark slot = clock d) :
    let G : OriginalTree k := ⟨j,C.plug U,clock,⟨hc,h0,hj⟩,e⟩
    (observedTreeLaw R G path mark).map (C.observedRead U e slot) =
      (rawLaw R clock C.stem).map (C.stemRead R clock) ⊗ₘ
        Kernel.prodMkLeft (C.SideSpins m) (terminalKernel R clock U) := by
  intro G
  let projectObserved : Marked.RawSample m (C.plug U) → ObservedTreeSample m k l :=
    fun z => (z.1, (fun i => spinAt (e i) z.2),
      fun i => fieldAlong R clock (C.plug U) (e (path i)) 0 z.2 (mark i))
  have hProject : Measurable projectObserved := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin (C.plug U) (e i)).comp measurable_snd
    · exact (measurable_fieldAlong R clock (C.plug U) (e (path i)) (mark i)).comp
        (measurable_const.prodMk measurable_snd)
  change ((rawLaw R clock (C.plug U)).map projectObserved).map (C.observedRead U e slot) = _
  rw [Measure.map_map (C.observedRead_measurable U e slot) hProject]
  have hRead : C.observedRead U e slot ∘ projectObserved = C.rawRead U R clock (terminalVector U) := by
    funext z
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · funext s
      change spinAt (e (e.symm (C.sideLeaf U s))) z.2 = C.sideSpins U z.2 s
      rw [Equiv.apply_symm_apply,C.spinAt_sideLeaf]
    · exact (vertex_entrance_disorder R clock (C.vertex U) ((z.1,0),z.2)).symm
    · change fieldAlong R clock (C.plug U) (e (path slot)) 0 z.2 (mark slot) =
        (C.stateRead U R clock ((z.1,0),z.2)).2.2
      rw [hpath,hmark]
      exact C.fieldAlong_suffixLeaf U R clock hc (z.1,0) z.2 u
    · funext v
      change spinAt (e (e.symm (C.suffixLeaf U v))) z.2 = spinAt v (C.suffix U z.2)
      rw [Equiv.apply_symm_apply,C.spinAt_suffixLeaf]
  rw [hRead,C.rawLaw_eq_compProd_atDepthTree R hR clock h0 hc hj U _ (terminalVector_measurable U)]
  rfl

@[expose] def labelTerminalSamples {m : ℕ} : {d : ℕ} → (U : FiniteTerminalGenealogy d) →
    FiniteCascadeGenealogy.Samples (Configuration m) U.asGenealogy → SpinAddress U → Configuration m
  | _, .leaf => fun x _ => x
  | _, .advance U => labelTerminalSamples U
  | _, .fork U V => fun x => Sum.elim (labelTerminalSamples U x.1) (labelTerminalSamples V x.2)

theorem labelTerminalSamples_measurable {m d : ℕ} (U : FiniteTerminalGenealogy d) :
    Measurable (labelTerminalSamples (m := m) U) := by
  apply Measurable.of_eval
  intro a
  induction U with
  | leaf => exact measurable_id
  | advance U ih => exact ih a
  | fork U V ihU ihV =>
    rcases a with a | a
    · exact (ihU a).comp measurable_fst
    · exact (ihV a).comp measurable_snd

theorem terminalVector_eq_labelTerminalSamples {m d : ℕ} (U : FiniteTerminalGenealogy d) :
    terminalVector (m := m) U = labelTerminalSamples U ∘ spins U := by
  funext r a
  induction U with
  | leaf => rfl
  | advance U ih => exact ih r.2 a
  | fork U V ihU ihV =>
    rcases a with a | a
    · exact ihU r.1 a
    · exact ihV r.2 a

theorem terminalKernel_eq_rowSpinKernel {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (clock : ℕ → Level) (hc : Antitone clock) (U : FiniteTerminalGenealogy d) :
    terminalKernel R clock U =
      (rowSpinKernel R clock (rowScheduleKernel R clock) U).map (labelTerminalSamples U) := by
  let _ := Subdivision.rowRecordKernel_markov_admissible R hR clock hc U
  rw [terminalKernel,rowSpinKernel,terminalVector_eq_labelTerminalSamples,
    Kernel.map_comp_right _ (measurable_spins U) (labelTerminalSamples_measurable U)]

@[expose] def clockChildProduct {m : ℕ} (R : CascadeRow m) (clock : ℕ → Level) :
    {d : ℕ} → (U : FiniteTerminalGenealogy d) →
    Kernel (RowEntrance m) (FiniteCascadeGenealogy.Samples (Configuration m) U.asGenealogy)
  | _, .leaf => rowGibbsKernel R
  | _, .fork U V => clockChildProduct R clock U ×ₖ clockChildProduct R clock V
  | _, @FiniteTerminalGenealogy.advance d U =>
      if clock (d+1) = clock d then clockChildProduct R clock U
      else rowSpinKernel R clock (rowScheduleKernel R clock) (.advance U)

theorem clockChildProduct_eq {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (clock : ℕ → Level) (hc : Antitone clock) (U : FiniteTerminalGenealogy d) :
    clockChildProduct R clock U = rowSpinKernel R clock (rowScheduleKernel R clock) U := by
  let hM := Subdivision.rowScheduleKernel_markov_admissible R hR clock hc
  induction U with
  | leaf => exact (rowSpinKernel_leaf R clock (rowScheduleKernel R clock)).symm
  | fork U V ihU ihV =>
    rw [clockChildProduct,ihU,ihV,rowSpinKernel_fork R clock _ hM]
  | @advance d U ih =>
    by_cases he : clock (d+1) = clock d
    · rw [clockChildProduct,ite_eq_left he,ih,rowSpinKernel_advance R clock _ hM]
      have hE : rowEndpointKernel R (clock (d+1)) (clock d) (rowScheduleKernel R clock d) =
          Kernel.id := by
        let _ := hM d
        rw [← he]
        exact rowEndpointKernel_self _ _ _
      rw [hE,Kernel.comp_id]
    · rw [clockChildProduct,ite_eq_right he]

theorem clockChildProduct_markov {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (clock : ℕ → Level) (hc : Antitone clock) (U : FiniteTerminalGenealogy d) :
    IsMarkovKernel (clockChildProduct R clock U) := by
  rw [clockChildProduct_eq R hR clock hc U]
  exact rowSpinKernel_markov R clock _ (Subdivision.rowScheduleKernel_markov_admissible R hR clock hc) U

@[expose] def observedLabels {k d : ℕ} (G : OriginalTree k) (C : NativeCut d G.depth)
    (U : FiniteTerminalGenealogy d) (h : G.tree = C.plug U) :
    Fin k ≃ SpinAddress (C.plug U) :=
  G.labels.trans (Equiv.cast (congrArg SpinAddress h))

private theorem originalTree_eq_cut {k d : ℕ} (G : OriginalTree k) (C : NativeCut d G.depth)
    (U : FiniteTerminalGenealogy d) (h : G.tree = C.plug U) :
    G = (⟨G.depth,C.plug U,G.level,G.schedule,observedLabels G C U h⟩ : OriginalTree k) := by
  cases G with
  | mk depth tree level schedule labels =>
    dsimp only at C h ⊢
    subst tree
    rfl

theorem physicalSummandLaw_eq_clockChildProduct {k d : ℕ} {H : HistoryTree k}
    (D : Trial) (X : ConnectedSummand H) (anchor mate : Fin k)
    (C : NativeCut d X.history.original.depth) (U : FiniteTerminalGenealogy d)
    (h : X.history.original.tree = C.plug U) (u : SpinAddress U)
    (hPath : observedLabels X.history.original C U h (X.original anchor) = C.suffixLeaf U u)
    (hClock : X.history.original.level d =
      pairMeet X.history.original (X.original anchor,X.original mate)) :
    let G := X.history.original
    let R := physicalRow D
    (physicalSummandLaw D X anchor mate).map
      (C.observedRead U (observedLabels G C U h) 0) =
      (rawLaw R G.level C.stem).map (C.stemRead R G.level) ⊗ₘ
        Kernel.prodMkLeft (C.SideSpins D.N)
          ((clockChildProduct R G.level U).map (labelTerminalSamples U)) := by
  intro G R
  let e := observedLabels G C U h
  let path := fun i : Fin 3 => if i = 0 then X.original anchor else
    if i = 1 then X.first.1 else X.second.1
  let mark := fun i : Fin 3 => if i = 0 then pairMeet G (X.original anchor,X.original mate) else
    if i = 1 then pairMeet G X.first else pairMeet G X.second
  have obs := C.observedTreeLaw_eq_compProd U R (physicalSourceRow_admissible D) G.level
    G.schedule.2.1 G.schedule.1 G.schedule.2.2 e path mark 0 u
    (by simpa only [path,ite_true] using hPath)
    (by simpa only [mark,ite_true] using hClock.symm)
  have hG := originalTree_eq_cut G C U h
  dsimp only at obs
  change (observedTreeLaw R G path mark).map (C.observedRead U e 0) = _
  rw [clockChildProduct_eq R (physicalSourceRow_admissible D) G.level G.schedule.1,
    ← terminalKernel_eq_rowSpinKernel R (physicalSourceRow_admissible D) G.level G.schedule.1]
  have hLaw : observedTreeLaw R G path mark =
      observedTreeLaw R (⟨G.depth,C.plug U,G.level,G.schedule,e⟩ : OriginalTree X.arity)
        path mark :=
    congrArg (fun J => observedTreeLaw R J path mark) hG
  rw [hLaw]
  exact obs

theorem physicalSummandLaw_has_clockChildProduct {k : ℕ} {H : HistoryTree k}
    (D : Trial) (X : ConnectedSummand H) (anchor mate : Fin k) :
    let G := X.history.original
    let R := physicalRow D
    let q := pairMeet G (X.original anchor,X.original mate)
    ∃ (d : ℕ) (C : NativeCut d G.depth) (U : FiniteTerminalGenealogy d)
      (u : SpinAddress U) (h : G.tree = C.plug U),
      let e := observedLabels G C U h
      e (X.original anchor) = C.suffixLeaf U u ∧ G.level d = q ∧
      (∀ s : C.SideLabel, pairMeet G (e.symm (C.sideLeaf U s),X.original anchor) < q) ∧
      (∀ a : SpinAddress U, q ≤ pairMeet G (e.symm (C.suffixLeaf U a),X.original anchor)) ∧
      (physicalSummandLaw D X anchor mate).map (C.observedRead U e 0) =
        (rawLaw R G.level C.stem).map (C.stemRead R G.level) ⊗ₘ
          Kernel.prodMkLeft (C.SideSpins D.N)
            ((clockChildProduct R G.level U).map (labelTerminalSamples U)) := by
  intro G R q
  obtain ⟨d,C,U,u,h,hA,hClock,hSide,hSuffix⟩ :=
    exists_atMeet G.tree G.level G.schedule.1
      (G.labels (X.original anchor)) (G.labels (X.original mate)) q rfl
  let e := observedLabels G C U h
  have hLeaf : ∀ i, HEq (G.labels i) (e i) := by
    intro i
    change HEq (G.labels i) (cast (congrArg SpinAddress h) (G.labels i))
    exact (cast_heq _ _).symm
  have hp : e (X.original anchor) = C.suffixLeaf U u :=
    eq_of_heq ((hLeaf _).symm.trans hA)
  have hm (v w : Fin X.arity) :
      pairMeet G (v,w) = meetLevel G.level (e v) (e w) := by
    unfold pairMeet
    have sameMeet {T V : FiniteTerminalGenealogy G.depth} (hh : T = V)
        (x y : SpinAddress T) (a b : SpinAddress V) (hx : HEq x a) (hy : HEq y b) :
        meetLevel G.level x y = meetLevel G.level a b := by
      subst V
      rw [eq_of_heq hx,eq_of_heq hy]
    exact sameMeet h _ _ _ _ (hLeaf _) (hLeaf _)
  refine ⟨d,C,U,u,h,hp,hClock,?_,?_,?_⟩
  · intro s
    rw [hm,Equiv.apply_symm_apply,hp]
    exact hSide s
  · intro a
    rw [hm,Equiv.apply_symm_apply,hp]
    exact hSuffix a
  · exact physicalSummandLaw_eq_clockChildProduct D X anchor mate C U h u hp hClock

@[expose] def namedSpins {m d j k : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (e : Fin k ≃ SpinAddress (C.plug U))
    (z : C.State m × (SpinAddress U → Configuration m)) : Fin k → Configuration m :=
  fun i => Sum.elim z.1.1 z.2 (C.classify U (e i))

theorem namedSpins_measurable {m d j k : ℕ} (C : NativeCut d j) (U : FiniteTerminalGenealogy d)
    (e : Fin k ≃ SpinAddress (C.plug U)) :
    Measurable (C.namedSpins (m := m) U e) := by
  apply Measurable.of_eval
  intro i
  unfold namedSpins
  cases h : C.classify U (e i) with
  | inl s => exact (measurable_pi_apply s).comp measurable_fst.fst
  | inr u => exact (measurable_pi_apply u).comp measurable_snd

theorem namedSpins_observedRead {m d j k l : ℕ} (C : NativeCut d j)
    (U : FiniteTerminalGenealogy d) (e : Fin k ≃ SpinAddress (C.plug U))
    (slot : Fin l) (y : ObservedTreeSample m k l) :
    C.namedSpins U e (C.observedRead U e slot y) = y.2.1 := by
  funext i
  have h := C.join_classify U (e i)
  unfold namedSpins
  cases ho : C.classify U (e i) with
  | inl s =>
    rw [ho] at h
    change C.sideLeaf U s = e i at h
    change y.2.1 (e.symm (C.sideLeaf U s)) = y.2.1 i
    rw [h,Equiv.symm_apply_apply]
  | inr u =>
    rw [ho] at h
    change C.suffixLeaf U u = e i at h
    change y.2.1 (e.symm (C.suffixLeaf U u)) = y.2.1 i
    rw [h,Equiv.symm_apply_apply]

theorem physicalSourceMoment_eq_clockChildProduct {k d : ℕ} {H : HistoryTree k}
    (D : Trial) (X : ConnectedSummand H) (anchor mate : Fin k)
    (C : NativeCut d X.history.original.depth) (U : FiniteTerminalGenealogy d)
    (h : X.history.original.tree = C.plug U) (u : SpinAddress U)
    (hPath : observedLabels X.history.original C U h (X.original anchor) = C.suffixLeaf U u)
    (hClock : X.history.original.level d =
      pairMeet X.history.original (X.original anchor,X.original mate))
    (F : (Fin X.arity → Configuration D.N) → ℝ) (hF : Measurable F) :
    let G := X.history.original
    let R := physicalRow D
    let e := observedLabels G C U h
    physicalSourceMoment D X anchor mate F =
      ∫ y, F (C.namedSpins U e y) * physicalRawPair D G X.first (C.namedSpins U e y) *
        physicalRawPair D G X.second (C.namedSpins U e y)
        ∂((rawLaw R G.level C.stem).map (C.stemRead R G.level) ⊗ₘ
          Kernel.prodMkLeft (C.SideSpins D.N)
            ((clockChildProduct R G.level U).map (labelTerminalSamples U))) := by
  intro G R e
  let obs := C.observedRead (m := D.N) U e (0 : Fin 3)
  let law := physicalSummandLaw D X anchor mate
  let f := fun σ => F σ * physicalRawPair D G X.first σ * physicalRawPair D G X.second σ
  have hRaw (ab : Fin X.arity × Fin X.arity) : Measurable (physicalRawPair D G ab) := by
    unfold physicalRawPair
    exact (measurable_of_finite _).sub measurable_const
  have hf : Measurable f := (hF.mul (hRaw X.first)).mul (hRaw X.second)
  have hm := hf.comp (C.namedSpins_measurable (m := D.N) U e)
  rw [← physicalSummandLaw_eq_clockChildProduct D X anchor mate C U h u hPath hClock]
  change (∫ y, f y.2.1 ∂law) = ∫ y, f (C.namedSpins U e y) ∂law.map obs
  have hobs : Measurable obs := C.observedRead_measurable U e (0 : Fin 3)
  calc
    _ = ∫ y, (f ∘ C.namedSpins U e) (obs y) ∂law := by
      congr 1
      funext y
      simp only [Function.comp_apply,obs,C.namedSpins_observedRead]
    _ = _ := (integral_map hobs.aemeasurable hm.aestronglyMeasurable).symm

end NativeCut

end SKUpper.Route
