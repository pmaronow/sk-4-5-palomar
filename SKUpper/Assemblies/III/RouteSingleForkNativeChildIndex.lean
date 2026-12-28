module
public import SKUpper.Assemblies.III.RouteSingleForkNativeCut
import all SKUpper.MarkedAdapters.NativeThermalPrefixV3
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open MeasureTheory ProbabilityTheory SKUpper.Marked
open scoped Classical ENNReal ProbabilityTheory

namespace SKUpper.Route.NativeCut

set_option backward.isDefEq.respectTransparency false

inductive ClockChild (clock : ℕ → Level) :
    {d : ℕ} → FiniteTerminalGenealogy d → {c : ℕ} → FiniteTerminalGenealogy c → Type
  | terminal : ClockChild clock .leaf .leaf
  | positive {j : ℕ} {U : FiniteTerminalGenealogy j} :
      clock (j+1) < clock j → ClockChild clock (.advance U) (.advance U)
  | plateau {j c : ℕ} {U : FiniteTerminalGenealogy j} {V : FiniteTerminalGenealogy c} :
      clock (j+1) = clock j → ClockChild clock U V → ClockChild clock (.advance U) V
  | left {j c : ℕ} {U W : FiniteTerminalGenealogy j} {V : FiniteTerminalGenealogy c} :
      ClockChild clock U V → ClockChild clock (.fork U W) V
  | right {j c : ℕ} {U W : FiniteTerminalGenealogy j} {V : FiniteTerminalGenealogy c} :
      ClockChild clock W V → ClockChild clock (.fork U W) V

namespace ClockChild

@[expose] def label {clock : ℕ → Level} :
    {d : ℕ} → {U : FiniteTerminalGenealogy d} → {c : ℕ} → {V : FiniteTerminalGenealogy c} →
    ClockChild clock U V → SpinAddress V → SpinAddress U
  | _, _, _, _, .terminal => id
  | _, _, _, _, .positive _ => id
  | _, _, _, _, .plateau _ C => C.label
  | _, _, _, _, .left C => fun a => Sum.inl (C.label a)
  | _, _, _, _, .right C => fun a => Sum.inr (C.label a)

theorem label_injective {clock : ℕ → Level} {d c : ℕ} {U : FiniteTerminalGenealogy d}
    {V : FiniteTerminalGenealogy c} (C : ClockChild clock U V) : Function.Injective C.label := by
  induction C with
  | terminal => exact Function.injective_id
  | positive h => exact Function.injective_id
  | plateau h C ih => exact ih
  | left C ih => exact Sum.inl_injective.comp ih
  | right C ih => exact Sum.inr_injective.comp ih

theorem depth_eq {clock : ℕ → Level} {d c : ℕ} {U : FiniteTerminalGenealogy d}
    {V : FiniteTerminalGenealogy c} (C : ClockChild clock U V) : clock c = clock d := by
  induction C with
  | terminal => rfl
  | positive h => rfl
  | plateau h C ih => exact ih.trans h.symm
  | left C ih => exact ih
  | right C ih => exact ih

theorem contactDepth_eq {clock : ℕ → Level} {d c : ℕ} {U : FiniteTerminalGenealogy d}
    {V : FiniteTerminalGenealogy c} (C : ClockChild clock U V) (i j : SpinAddress V) :
    observationCommonLevel U (C.label i) (C.label j) = observationCommonLevel V i j := by
  induction C with
  | terminal => rfl
  | positive h => rfl
  | plateau h C ih => exact ih i j
  | left C ih => exact ih i j
  | right C ih => exact ih i j

open private observationCommonLevel_le_depthV3 from SKUpper.MarkedAdapters.NativeThermalPrefixV3

theorem meet_gt {clock : ℕ → Level} {d c : ℕ} {U : FiniteTerminalGenealogy d}
    {V : FiniteTerminalGenealogy c} (C : ClockChild clock U V) (hc : Antitone clock)
    (h0 : clock 0 = 1) (ht : clock d < 1) (i j : SpinAddress V) :
    clock d < meetLevel clock i j := by
  induction C with
  | terminal =>
    simpa only [meetLevel,observationCommonLevel,h0] using ht
  | @positive k T h =>
    exact h.trans_le (hc (observationCommonLevel_le_depthV3 T i j))
  | plateau h C ih =>
    rw [h]
    exact ih (h ▸ ht) i j
  | left C ih => exact ih ht i j
  | right C ih => exact ih ht i j

@[expose] def relevel {clock : ℕ → Level} (e : Level ≃o Level) :
    {d : ℕ} → {U : FiniteTerminalGenealogy d} → {c : ℕ} → {V : FiniteTerminalGenealogy c} →
    ClockChild clock U V → ClockChild (e ∘ clock) U V
  | _, _, _, _, .terminal => .terminal
  | _, _, _, _, .positive h => .positive (e.strictMono h)
  | _, _, _, _, .plateau h C => .plateau (congrArg e h) (C.relevel e)
  | _, _, _, _, .left C => .left (C.relevel e)
  | _, _, _, _, .right C => .right (C.relevel e)

theorem label_relevel {clock : ℕ → Level} {d c : ℕ} {U : FiniteTerminalGenealogy d}
    {V : FiniteTerminalGenealogy c} (C : ClockChild clock U V) (e : Level ≃o Level) :
    (C.relevel e).label = C.label := by
  funext i
  induction C with
  | terminal => rfl
  | positive h => rfl
  | plateau h C ih => exact ih i
  | left C ih => exact congrArg Sum.inl (ih i)
  | right C ih => exact congrArg Sum.inr (ih i)

@[expose] def project {m : ℕ} {clock : ℕ → Level} :
    {d : ℕ} → {U : FiniteTerminalGenealogy d} → {c : ℕ} → {V : FiniteTerminalGenealogy c} →
      ClockChild clock U V →
      FiniteCascadeGenealogy.Samples (Configuration m) U.asGenealogy →
      FiniteCascadeGenealogy.Samples (Configuration m) V.asGenealogy
  | _, _, _, _, .terminal => id
  | _, _, _, _, .positive _ => id
  | _, _, _, _, .plateau _ C => C.project
  | _, _, _, _, .left C => C.project ∘ Prod.fst
  | _, _, _, _, .right C => C.project ∘ Prod.snd

theorem project_measurable {m d c : ℕ} {clock : ℕ → Level}
    {U : FiniteTerminalGenealogy d} {V : FiniteTerminalGenealogy c} (C : ClockChild clock U V) :
    Measurable (C.project (m := m)) := by
  induction C with
  | terminal => exact measurable_id
  | positive h => exact measurable_id
  | plateau h C ih => exact ih
  | left C ih => exact ih.comp measurable_fst
  | right C ih => exact ih.comp measurable_snd

theorem label_project {m d c : ℕ} {clock : ℕ → Level}
    {U : FiniteTerminalGenealogy d} {V : FiniteTerminalGenealogy c} (C : ClockChild clock U V)
    (x : FiniteCascadeGenealogy.Samples (Configuration m) U.asGenealogy) (i : SpinAddress V) :
    labelTerminalSamples U x (C.label i) = labelTerminalSamples V (C.project x) i := by
  induction C with
  | terminal => rfl
  | positive h => rfl
  | plateau h C ih => exact ih x i
  | left C ih => exact ih x.1 i
  | right C ih => exact ih x.2 i

theorem map_clockChildProduct {m d c : ℕ} {clock : ℕ → Level}
    {U : FiniteTerminalGenealogy d} {V : FiniteTerminalGenealogy c} (C : ClockChild clock U V)
    (R : CascadeRow m) (hR : AdmissibleRow R) (hc : Antitone clock) :
    (clockChildProduct R clock U).map C.project =
      rowSpinKernel R clock (rowScheduleKernel R clock) V := by
  induction C with
  | terminal => rw [clockChildProduct,project,Kernel.map_id,rowSpinKernel_leaf]
  | positive h => rw [clockChildProduct,ite_eq_right h.ne,project,Kernel.map_id]
  | plateau h C ih => rw [clockChildProduct,ite_eq_left h,project,ih]
  | @left j c U W V C ih =>
    let _ := clockChildProduct_markov R hR clock hc U
    let _ := clockChildProduct_markov R hR clock hc W
    rw [clockChildProduct,project,Kernel.map_comp_right _ measurable_fst C.project_measurable,
      ← Kernel.fst_eq,Kernel.fst_prod,ih]
  | @right j c U W V C ih =>
    let _ := clockChildProduct_markov R hR clock hc U
    let _ := clockChildProduct_markov R hR clock hc W
    rw [clockChildProduct,project,Kernel.map_comp_right _ measurable_snd C.project_measurable,
      ← Kernel.snd_eq,Kernel.snd_prod,ih]

theorem exists_for_label {clock : ℕ → Level} {d : ℕ}
    (U : FiniteTerminalGenealogy d) (hc : Antitone clock) (i : SpinAddress U) :
    ∃ (c : ℕ) (V : FiniteTerminalGenealogy c) (C : ClockChild clock U V) (u : SpinAddress V),
      C.label u = i := by
  induction U with
  | leaf =>
    exact ⟨0,.leaf,.terminal,i,rfl⟩
  | @advance d U ih =>
    rcases (hc (Nat.le_succ d)).lt_or_eq with h | h
    · exact ⟨d+1,.advance U,.positive h,i,rfl⟩
    · obtain ⟨c,V,C,u,hu⟩ := ih i
      exact ⟨c,V,.plateau h C,u,hu⟩
  | fork U V ihU ihV =>
    rcases i with i | i
    · obtain ⟨c,W,C,u,hu⟩ := ihU i
      exact ⟨c,W,.left C,u,congrArg Sum.inl hu⟩
    · obtain ⟨c,W,C,u,hu⟩ := ihV i
      exact ⟨c,W,.right C,u,congrArg Sum.inr hu⟩

theorem exists_for_pair {clock : ℕ → Level} {d : ℕ}
    (U : FiniteTerminalGenealogy d) (hc : Antitone clock) (i j : SpinAddress U)
    (h : clock d < meetLevel clock i j) :
    ∃ (c : ℕ) (V : FiniteTerminalGenealogy c) (C : ClockChild clock U V) (u v : SpinAddress V),
      C.label u = i ∧ C.label v = j := by
  induction U with
  | leaf =>
    exact ⟨0,.leaf,.terminal,i,j,rfl,rfl⟩
  | @advance d U ih =>
    rcases (hc (Nat.le_succ d)).lt_or_eq with ht | ht
    · exact ⟨d+1,.advance U,.positive ht,i,j,rfl,rfl⟩
    · obtain ⟨c,V,C,u,v,hu,hv⟩ := ih i j (ht ▸ h)
      exact ⟨c,V,.plateau ht C,u,v,hu,hv⟩
  | @fork d U V ihU ihV =>
    rcases i with i | i <;> rcases j with j | j
    · obtain ⟨c,W,C,u,v,hu,hv⟩ := ihU i j h
      exact ⟨c,W,.left C,u,v,congrArg Sum.inl hu,congrArg Sum.inl hv⟩
    · exact (lt_irrefl (clock d) h).elim
    · exact (lt_irrefl (clock d) h).elim
    · obtain ⟨c,W,C,u,v,hu,hv⟩ := ihV i j h
      exact ⟨c,W,.right C,u,v,congrArg Sum.inr hu,congrArg Sum.inr hv⟩

end ClockChild

end SKUpper.Route.NativeCut
