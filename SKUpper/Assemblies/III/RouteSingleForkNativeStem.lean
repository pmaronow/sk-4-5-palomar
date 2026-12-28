module
public import SKUpper.Assemblies.III.RouteSingleForkNativeCut
public import SKUpper.MarkedAdapters.NativeTerminalForkV3
public import SKUpper.MarkedAdapters.ObservedRecordSubdivisionV3
import all SKUpper.Assemblies.III.RouteSingleForkNativeCut
import all SKUpper.Assemblies.III.RouteSingleForkPhysicalState
import all SKUpper.MarkedAdapters.NativeTerminalForkV3
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open MeasureTheory ProbabilityTheory SKUpper.Marked
open scoped ENNReal ProbabilityTheory Classical

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false

inductive UnaryTail (d : ℕ) : ℕ → Type
  | here : UnaryTail d d
  | advance {c : ℕ} : UnaryTail d c → UnaryTail d (c+1)

namespace UnaryTail

open NativeCut (terminalVector terminalVector_measurable terminalKernel)

@[expose] def plug {d : ℕ} : {c : ℕ} → UnaryTail d c → FiniteTerminalGenealogy d →
    FiniteTerminalGenealogy c
  | _, .here, U => U
  | _, .advance P, U => .advance (P.plug U)

@[expose] def entrance {m d : ℕ} (R : CascadeRow m) (clock : ℕ → Level) :
    {c : ℕ} → (P : UnaryTail d c) → (U : FiniteTerminalGenealogy d) →
    RowEntrance m × RowRecords m (P.plug U) → RowEntrance m
  | _, .here, _ => Prod.fst
  | _, @UnaryTail.advance _ c P, U => fun z =>
      P.entrance R clock U (advanceRowEntrance R (clock (c+1)) (clock c) (z.1,z.2.1),z.2.2)

theorem entrance_measurable {m d c : ℕ} (P : UnaryTail d c) (U : FiniteTerminalGenealogy d)
    (R : CascadeRow m) (clock : ℕ → Level) : Measurable (P.entrance R clock U) := by
  induction P with
  | here => exact measurable_fst
  | @advance c P ih =>
    exact ih.comp (((measurable_advanceRowEntrance R (clock (c+1)) (clock c)).comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)

theorem depth_le {d c : ℕ} (P : UnaryTail d c) : d ≤ c := by
  induction P with
  | here => exact le_rfl
  | advance P ih => exact ih.trans (Nat.le_succ _)

open private observe observe_advance from SKUpper.Assemblies.III.RouteSingleForkPhysicalState
open private rowFieldEndpointV3_self from SKUpper.MarkedAdapters.NativeTerminalForkV3

theorem entranceKernel_eq {m d c : ℕ} (P : UnaryTail d c) (U : FiniteTerminalGenealogy d)
    (R : CascadeRow m) (hR : AdmissibleRow R) (clock : ℕ → Level) (hc : Antitone clock) :
    (Kernel.id ×ₖ rowRecordKernel R clock (rowScheduleKernel R clock) (P.plug U)).map
      (P.entrance R clock U) = rowFieldEndpointV3 R (clock c) (clock d) := by
  change observe R clock (rowScheduleKernel R clock) (P.plug U) (P.entrance R clock U) = _
  let edge := rowScheduleKernel R clock
  have he := Subdivision.rowScheduleKernel_markov_admissible R hR clock hc
  induction P with
  | here =>
    let _ := rowRecordKernel_markov R clock edge he U
    change (Kernel.id ×ₖ rowRecordKernel R clock edge U).map Prod.fst = _
    rw [← Kernel.fst_eq,Kernel.fst_prod,rowFieldEndpointV3_self R hR]
  | @advance c P ih =>
    change observe R clock edge (.advance (P.plug U))
      (fun z => P.entrance R clock U
        (advanceRowEntrance R (clock (c+1)) (clock c) (z.1,z.2.1),z.2.2)) = _
    rw [observe_advance R clock edge he _ _ (P.entrance_measurable U R clock),ih]
    change rowFieldEndpointV3 R (clock c) (clock d) ∘ₖ
      rowFieldEndpointV3 R (clock (c+1)) (clock c) = _
    exact rowFieldEndpointV3_comp R hR _ _ _ (hc (Nat.le_succ c)) (hc P.depth_le)

@[expose] def suffix {m d : ℕ} : {c : ℕ} → (P : UnaryTail d c) →
    (U : FiniteTerminalGenealogy d) → RowRecords m (P.plug U) → RowRecords m U
  | _, .here, _, r => r
  | _, .advance P, U, r => P.suffix U r.2

theorem suffix_measurable {m d c : ℕ} (P : UnaryTail d c) (U : FiniteTerminalGenealogy d) :
    Measurable (P.suffix (m := m) U) := by
  induction P with
  | here => exact measurable_id
  | advance P ih => exact ih.comp measurable_snd

@[expose] def jointRead {m d c : ℕ} (P : UnaryTail d c) (U : FiniteTerminalGenealogy d)
    (R : CascadeRow m) (clock : ℕ → Level) (z : RowEntrance m × RowRecords m (P.plug U)) :
    RowEntrance m × (SpinAddress U → Configuration m) :=
  (P.entrance R clock U z,terminalVector U (P.suffix U z.2))

theorem jointRead_measurable {m d c : ℕ} (P : UnaryTail d c) (U : FiniteTerminalGenealogy d)
    (R : CascadeRow m) (clock : ℕ → Level) : Measurable (P.jointRead U R clock) :=
  (P.entrance_measurable U R clock).prodMk
    ((terminalVector_measurable U).comp ((P.suffix_measurable U).comp measurable_snd))

theorem jointKernel_eq {m d c : ℕ} (P : UnaryTail d c) (U : FiniteTerminalGenealogy d)
    (R : CascadeRow m) (hR : AdmissibleRow R) (clock : ℕ → Level) (hc : Antitone clock) :
    (Kernel.id ×ₖ rowRecordKernel R clock (rowScheduleKernel R clock) (P.plug U)).map
      (P.jointRead U R clock) =
      (Kernel.id ×ₖ NativeCut.terminalKernel R clock U) ∘ₖ rowFieldEndpointV3 R (clock c) (clock d) := by
  let edge := rowScheduleKernel R clock
  have he := Subdivision.rowScheduleKernel_markov_admissible R hR clock hc
  change observe R clock edge (P.plug U) (P.jointRead U R clock) = _
  induction P with
  | here =>
    let _ := rowRecordKernel_markov R clock edge he U
    change (Kernel.id ×ₖ rowRecordKernel R clock edge U).map (Prod.map id (terminalVector U)) = _
    rw [← Kernel.map_prod_map _ _ measurable_id (terminalVector_measurable U),Kernel.map_id,
      rowFieldEndpointV3_self R hR,Kernel.comp_id]
    rfl
  | @advance c P ih =>
    change observe R clock edge (.advance (P.plug U))
      (fun z => P.jointRead U R clock
        (advanceRowEntrance R (clock (c+1)) (clock c) (z.1,z.2.1),z.2.2)) = _
    rw [observe_advance R clock edge he _ _ (P.jointRead_measurable U R clock),ih,Kernel.comp_assoc]
    change _ ∘ₖ (rowFieldEndpointV3 R (clock c) (clock d) ∘ₖ
      rowFieldEndpointV3 R (clock (c+1)) (clock c)) = _
    rw [rowFieldEndpointV3_comp R hR _ _ _ (hc (Nat.le_succ c)) (hc P.depth_le)]

end UnaryTail

namespace NativeCut

@[expose] def withTail {d c : ℕ} (P : UnaryTail d c) :
    {j : ℕ} → NativeCut c j → NativeCut d j
  | _, .here => go P
  | _, .advance B => .advance (withTail P B)
  | _, .left B T => .left (withTail P B) T
  | _, .right T B => .right T (withTail P B)
where
  go : {c : ℕ} → UnaryTail d c → NativeCut d c
  | _, .here => .here
  | _, .advance P => .advance (go P)

theorem withTail_plug {d c j : ℕ} (P : UnaryTail d c) (B : NativeCut c j)
    (U : FiniteTerminalGenealogy d) : (B.withTail P).plug U = B.plug (P.plug U) := by
  induction B with
  | here =>
    induction P with
    | here => rfl
    | advance P ih => exact congrArg FiniteTerminalGenealogy.advance ih
  | advance B ih => exact congrArg FiniteTerminalGenealogy.advance ih
  | left B T ih => exact congrArg (fun V => FiniteTerminalGenealogy.fork V T) ih
  | right T B ih => exact congrArg (FiniteTerminalGenealogy.fork T) ih

private theorem withTail_here_sideDepths {d c : ℕ} (P : UnaryTail d c) :
    (((NativeCut.here : NativeCut c c).withTail P).sideDepths) = [] := by
  induction P with
  | here => rfl
  | advance P ih => exact ih

private theorem depth_le {d j : ℕ} (C : NativeCut d j) : d ≤ j := by
  induction C with
  | here => exact le_rfl
  | advance C ih => exact ih.trans (Nat.le_succ _)
  | left C T ih => exact ih
  | right T C ih => exact ih

theorem exists_lastSide {d j : ℕ} (C : NativeCut d j) :
    (∃ P : UnaryTail d j, C = (NativeCut.here : NativeCut j j).withTail P) ∨
      ∃ (c : ℕ) (B : NativeCut c j) (P : UnaryTail d c),
        C = B.withTail P ∧ c ∈ C.sideDepths ∧ ∀ n ∈ C.sideDepths, c ≤ n := by
  induction C with
  | here => exact Or.inl ⟨.here,rfl⟩
  | @advance j C ih =>
    rcases ih with ⟨P,hC⟩ | ⟨c,B,P,hC,hMem,hMin⟩
    · exact Or.inl ⟨.advance P,congrArg NativeCut.advance hC⟩
    · exact Or.inr ⟨c,.advance B,P,congrArg NativeCut.advance hC,hMem,hMin⟩
  | @left j C T ih =>
    rcases ih with ⟨P,hC⟩ | ⟨c,B,P,hC,hMem,hMin⟩
    · refine Or.inr ⟨j,.left .here T,P,congrArg (fun X => NativeCut.left X T) hC,
        List.mem_cons_self,?_⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact le_rfl
      · rw [hC,withTail_here_sideDepths] at hn
        exact False.elim (List.not_mem_nil hn)
    · refine Or.inr ⟨c,.left B T,P,congrArg (fun X => NativeCut.left X T) hC,
        List.mem_cons_of_mem _ hMem,?_⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact B.depth_le
      · exact hMin n hn
  | @right j T C ih =>
    rcases ih with ⟨P,hC⟩ | ⟨c,B,P,hC,hMem,hMin⟩
    · refine Or.inr ⟨j,.right T .here,P,congrArg (NativeCut.right T) hC,
        List.mem_cons_self,?_⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact le_rfl
      · rw [hC,withTail_here_sideDepths] at hn
        exact False.elim (List.not_mem_nil hn)
    · refine Or.inr ⟨c,.right T B,P,congrArg (NativeCut.right T) hC,
        List.mem_cons_of_mem _ hMem,?_⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact B.depth_le
      · exact hMin n hn

end NativeCut

namespace NativeCut

open private rawLaw_eq_compProd_atDepthTree from SKUpper.Assemblies.III.RouteSingleForkNativeCut
open private observe observe_apply from SKUpper.Assemblies.III.RouteSingleForkPhysicalState

@[instance_reducible] private def record_inhabited {m d : ℕ} (U : FiniteTerminalGenealogy d) :
    Inhabited (RowRecords m U) := by
  induction U with
  | leaf => exact inferInstanceAs (Inhabited (Configuration m))
  | advance U ih => exact ⟨(0,ih.default)⟩
  | fork U V ihU ihV => exact ⟨(ihU.default,ihV.default)⟩

theorem stemLaw_eq_unaryAdvance {m d c j : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (R : CascadeRow m) (hR : AdmissibleRow R)
    (clock : ℕ → Level) (hc : Antitone clock) (h0 : clock 0 = 1) (hj : clock j = 0) :
    (rawLaw R clock (B.plug (P.plug U))).map
      (fun z =>
        let w := B.rawRead (P.plug U) R clock id z
        (w.1.1,P.entrance R clock U (w.1.2,w.2))) =
      (Kernel.id ∥ₖ rowFieldEndpointV3 R (clock c) (clock d)) ∘ₘ
        (rawLaw R clock B.stem).map (B.stemRead R clock) := by
  let V := P.plug U
  let S := B.SideSpins m
  let ν := (rawLaw R clock B.stem).map (B.stemRead R clock)
  let K := rowRecordKernel R clock (rowScheduleKernel R clock) V
  let E := rowFieldEndpointV3 R (clock c) (clock d)
  let f := P.entrance R clock U
  let M : (S × RowEntrance m) × RowRecords m V → S × RowEntrance m :=
    fun z => (z.1.1,f (z.1.2,z.2))
  have hf := P.entrance_measurable U R clock
  have hM : Measurable M := measurable_fst.fst.prodMk
    (hf.comp (measurable_fst.snd.prodMk measurable_snd))
  let _ := record_inhabited (m := m) V
  let _ : IsMarkovKernel K := Subdivision.rowRecordKernel_markov_admissible R hR clock hc V
  let row := (Marked.normalizedRowLawsV3.1 m R hR)
  let _ : IsProbabilityMeasure (rawLaw R clock B.stem) :=
    row.2.2.2.2.2.2.2 j clock B.stem h0 hc hj
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (B.stemRead_measurable R clock).aemeasurable).2 inferInstance
  have hE := P.entranceKernel_eq U R hR clock hc
  change observe R clock (rowScheduleKernel R clock) V f = E at hE
  let _ : IsMarkovKernel (observe R clock (rowScheduleKernel R clock) V f) :=
    Kernel.IsMarkovKernel.map _ hf
  let _ : IsMarkovKernel E := hE ▸ inferInstance
  have hFull := B.rawLaw_eq_compProd_atDepthTree R hR clock h0 hc hj V id measurable_id
  change (rawLaw R clock (B.plug V)).map
    (M ∘ B.rawRead V R clock id) = (Kernel.id ∥ₖ E) ∘ₘ ν
  rw [← Measure.map_map hM (B.rawRead_measurable V R clock id measurable_id),hFull,Kernel.map_id]
  change (ν ⊗ₘ Kernel.prodMkLeft S K).map M = _
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hM,Measure.lintegral_compProd
    (f := fun z => g (M z)) (hg.comp hM)]
  change _ = ∫⁻ z, g z ∂ν.bind (Kernel.id ∥ₖ E)
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
  apply lintegral_congr
  intro z
  rw [Kernel.prodMkLeft_apply,Kernel.parallelComp_apply,Kernel.id_apply,Measure.dirac_prod,
    lintegral_map hg measurable_prodMk_left]
  rw [← hE,observe_apply R clock _
    (Subdivision.rowScheduleKernel_markov_admissible R hR clock hc) _ _ hf]
  exact (lintegral_map (μ := K z.2) (f := fun a => g (z.1,a))
    (g := fun r => f (z.2,r))
    (hg.comp measurable_prodMk_left) (hf.comp measurable_prodMk_left)).symm

theorem rawLaw_eq_unaryAdvance_childProduct {m d c j : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (R : CascadeRow m) (hR : AdmissibleRow R)
    (clock : ℕ → Level) (hc : Antitone clock) (h0 : clock 0 = 1) (hj : clock j = 0) :
    (rawLaw R clock (B.plug (P.plug U))).map
      (fun z =>
        let w := B.rawRead (P.plug U) R clock id z
        let a := P.jointRead U R clock (w.1.2,w.2)
        ((w.1.1,a.1),a.2)) =
      ((Kernel.id ∥ₖ rowFieldEndpointV3 R (clock c) (clock d)) ∘ₘ
        (rawLaw R clock B.stem).map (B.stemRead R clock)) ⊗ₘ
          Kernel.prodMkLeft (B.SideSpins m) (terminalKernel R clock U) := by
  let V := P.plug U
  let S := B.SideSpins m
  let ν := (rawLaw R clock B.stem).map (B.stemRead R clock)
  let K := rowRecordKernel R clock (rowScheduleKernel R clock) V
  let E := rowFieldEndpointV3 R (clock c) (clock d)
  let T := terminalKernel R clock U
  let f := P.jointRead U R clock
  let M : (S × RowEntrance m) × RowRecords m V → (S × RowEntrance m) × (SpinAddress U → Configuration m) :=
    fun z => let a := f (z.1.2,z.2); ((z.1.1,a.1),a.2)
  have hf := P.jointRead_measurable U R clock
  have hM : Measurable M := by
    have ho : Measurable (fun z : (S × RowEntrance m) × RowRecords m V => f (z.1.2,z.2)) :=
      hf.comp (measurable_fst.snd.prodMk measurable_snd)
    exact (measurable_fst.fst.prodMk ho.fst).prodMk ho.snd
  let _ := record_inhabited (m := m) V
  let _ : IsMarkovKernel K := Subdivision.rowRecordKernel_markov_admissible R hR clock hc V
  let _ : IsMarkovKernel T := terminalKernel_markov R hR clock hc U
  let row := Marked.normalizedRowLawsV3.1 m R hR
  let _ : IsProbabilityMeasure (rawLaw R clock B.stem) :=
    row.2.2.2.2.2.2.2 j clock B.stem h0 hc hj
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (B.stemRead_measurable R clock).aemeasurable).2 inferInstance
  have hEntrance := P.entranceKernel_eq U R hR clock hc
  have hMeas := P.entrance_measurable U R clock
  let _ : IsMarkovKernel ((Kernel.id ×ₖ K).map (P.entrance R clock U)) :=
    Kernel.IsMarkovKernel.map _ hMeas
  let _ : IsMarkovKernel E := by
    change IsMarkovKernel (rowFieldEndpointV3 R (clock c) (clock d))
    rw [← hEntrance]
    infer_instance
  have hRead := P.jointKernel_eq U R hR clock hc
  change observe R clock (rowScheduleKernel R clock) V f = (Kernel.id ×ₖ T) ∘ₖ E at hRead
  have hFull := B.rawLaw_eq_compProd_atDepthTree R hR clock h0 hc hj V id measurable_id
  change (rawLaw R clock (B.plug V)).map (M ∘ B.rawRead V R clock id) =
    (((Kernel.id ∥ₖ E) ∘ₘ ν) ⊗ₘ Kernel.prodMkLeft S T)
  rw [← Measure.map_map hM (B.rawRead_measurable V R clock id measurable_id),hFull,Kernel.map_id]
  change (ν ⊗ₘ Kernel.prodMkLeft S K).map M = _
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hM,Measure.lintegral_compProd (f := fun z => g (M z)) (hg.comp hM),
    Measure.lintegral_compProd hg]
  let q (z : S × RowEntrance m) := ∫⁻ w, g (z,w) ∂Kernel.prodMkLeft S T z
  have hq : Measurable q := hg.lintegral_kernel_prod_right'
  change _ = ∫⁻ z, q z ∂ν.bind (Kernel.id ∥ₖ E)
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hq.aemeasurable]
  apply lintegral_congr
  intro z
  rw [Kernel.prodMkLeft_apply,Kernel.parallelComp_apply,Kernel.id_apply,Measure.dirac_prod,
    lintegral_map hq measurable_prodMk_left]
  let g₀ (a : RowEntrance m × (SpinAddress U → Configuration m)) := g ((z.1,a.1),a.2)
  have hg₀ : Measurable g₀ :=
    hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hs : ((K z.2).map (fun r => f (z.2,r))) =
      (((Kernel.id ×ₖ T) ∘ₖ E) z.2) := by
    rw [← hRead,observe_apply R clock _
      (Subdivision.rowScheduleKernel_markov_admissible R hR clock hc) V f hf]
  change (∫⁻ b, g₀ (f (z.2,b)) ∂K z.2) = _
  rw [← lintegral_map (μ := K z.2) (f := g₀) (g := fun r => f (z.2,r))
    hg₀ (hf.comp measurable_prodMk_left),hs,Kernel.lintegral_comp _ _ _ hg₀]
  apply lintegral_congr
  intro a
  rw [Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
    lintegral_map hg₀ measurable_prodMk_left]
  rfl

theorem stemLaw_eq_observedTreeLaw {m d j k : ℕ} (B : NativeCut d j)
    (R : CascadeRow m) (hR : AdmissibleRow R) (clock : ℕ → Level)
    (hc : Antitone clock) (h0 : clock 0 = 1) (hj : clock j = 0)
    (e : Fin k ≃ SpinAddress B.stem) (u : SpinAddress (finiteCascadeLinearTerminalTree d)) :
    let ghost := finiteCascadeLinearTerminalTree d
    let G : OriginalTree k := ⟨j,B.stem,clock,⟨hc,h0,hj⟩,e⟩
    (rawLaw R clock B.stem).map (B.stemRead R clock) =
      (observedTreeLaw R G (fun _ : Fin 1 => e.symm (B.suffixLeaf ghost u)) (fun _ => clock d)).map
        (Prod.fst ∘ B.observedRead ghost e 0) := by
  intro ghost G
  let path := fun _ : Fin 1 => e.symm (B.suffixLeaf ghost u)
  let mark := fun _ : Fin 1 => clock d
  let law := observedTreeLaw R G path mark
  let ν := (rawLaw R clock B.stem).map (B.stemRead R clock)
  let K := terminalKernel R clock ghost
  let _ : IsMarkovKernel K := terminalKernel_markov R hR clock hc ghost
  let row := Marked.normalizedRowLawsV3.1 m R hR
  let _ : IsProbabilityMeasure (rawLaw R clock B.stem) := row.2.2.2.2.2.2.2 j clock B.stem h0 hc hj
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (B.stemRead_measurable R clock).aemeasurable).2 inferInstance
  have hlaw := B.observedTreeLaw_eq_compProd ghost R hR clock h0 hc hj e path mark 0 u
    (e.apply_symm_apply _) rfl
  change law.map (B.observedRead ghost e 0) = ν ⊗ₘ Kernel.prodMkLeft (B.SideSpins m) K at hlaw
  change ν = law.map (Prod.fst ∘ B.observedRead ghost e 0)
  rw [← Measure.map_map measurable_fst (B.observedRead_measurable ghost e 0),hlaw]
  exact (Measure.fst_compProd _ _).symm

theorem stemLaw_eq_of_fixed_contacts {m d c j k n : ℕ}
    (B : NativeCut d j) (C : NativeCut c k)
    (R : CascadeRow m) (hR : AdmissibleRow R) (clock nextClock : ℕ → Level)
    (hc : Antitone clock) (hn : Antitone nextClock) (h0 : clock 0 = 1) (hn0 : nextClock 0 = 1)
    (hj : clock j = 0) (hk : nextClock k = 0)
    (e : Fin n ≃ SpinAddress B.stem) (e' : Fin n ≃ SpinAddress C.stem)
    (r : B.SideLabel ≃ C.SideLabel)
    (u : SpinAddress (finiteCascadeLinearTerminalTree d))
    (v : SpinAddress (finiteCascadeLinearTerminalTree c))
    (hSide : ∀ s, e.symm (B.sideLeaf (finiteCascadeLinearTerminalTree d) s) =
      e'.symm (C.sideLeaf (finiteCascadeLinearTerminalTree c) (r s)))
    (hGhost : e.symm (B.suffixLeaf (finiteCascadeLinearTerminalTree d) u) =
      e'.symm (C.suffixLeaf (finiteCascadeLinearTerminalTree c) v))
    (hLevel : clock d = nextClock c)
    (hMeet : ∀ i j : Fin n, meetLevel clock (e i) (e j) = meetLevel nextClock (e' i) (e' j)) :
    (rawLaw R clock B.stem).map (B.stemRead R clock) =
      ((rawLaw R nextClock C.stem).map (C.stemRead R nextClock)).map
        (Prod.map (fun σ => σ ∘ r) id) := by
  let X := finiteCascadeLinearTerminalTree d
  let Y := finiteCascadeLinearTerminalTree c
  let G : OriginalTree n := ⟨j,B.stem,clock,⟨hc,h0,hj⟩,e⟩
  let J : OriginalTree n := ⟨k,C.stem,nextClock,⟨hn,hn0,hk⟩,e'⟩
  let path := fun _ : Fin 1 => e.symm (B.suffixLeaf X u)
  let mark := fun _ : Fin 1 => clock d
  have hPath : (fun _ : Fin 1 => e'.symm (C.suffixLeaf Y v)) = path := funext fun _ => hGhost.symm
  have hMark : (fun _ : Fin 1 => nextClock c) = mark := funext fun _ => hLevel.symm
  have h := observedRecordSubdivisionV3 m n 1 R hR G J hMeet path mark
  have hB := stemLaw_eq_observedTreeLaw B R hR clock hc h0 hj e u
  have hC := stemLaw_eq_observedTreeLaw C R hR nextClock hn hn0 hk e' v
  change _ = (observedTreeLaw R G path mark).map (Prod.fst ∘ B.observedRead X e 0) at hB
  change _ = (observedTreeLaw R J (fun _ : Fin 1 => e'.symm (C.suffixLeaf Y v))
    (fun _ => nextClock c)).map (Prod.fst ∘ C.observedRead Y e' 0) at hC
  rw [hPath,hMark] at hC
  rw [hB,hC,h]
  have hReindex : Measurable (Prod.map (fun (σ : C.SideSpins m) => σ ∘ r)
      (id : RowEntrance m → RowEntrance m)) :=
    (Measurable.of_eval fun s => measurable_pi_apply (r s)).prodMap measurable_id
  rw [Measure.map_map hReindex (measurable_fst.comp (C.observedRead_measurable Y e' 0))]
  congr 1
  funext y
  refine Prod.ext ?_ rfl
  funext s
  exact congrArg (fun i => y.2.1 i) (hSide s)

end NativeCut
end SKUpper.Route
