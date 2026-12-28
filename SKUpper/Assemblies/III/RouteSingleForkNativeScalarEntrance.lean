module
public import SKUpper.Assemblies.III.RouteSingleForkNativeChartTransport
public import SKUpper.Assemblies.VI.ReservedScalarResponseRestartV5
import all SKUpper.Assemblies.III.RouteSingleForkNativeChartTransport
import all SKUpper.Assemblies.III.RouteSingleForkNativeChildTransport
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory

namespace SKUpper.Route
open Marked Marked.NativeSchedule NativeCut
open private spinAddress_nonempty from SKUpper.Assemblies.III.RouteSingleForkNativeChildTransport
open private unary_ghost_eq spinAddress_finite from SKUpper.Assemblies.III.RouteSingleForkNativeChartTransport

def singleForkChartScalarClock {D : Trial} {choices : SourceChoices D}
    (J : Marked.NativeSchedule.RowIndex choices singleForkFamily) (w v : ℝ × ℝ)
    (q : SingleForkExterior) : ℕ → Level :=
  varianceMap D ∘ singleForkChartClock J w v q

theorem singleForkChartScalarEntrance_transport {D : Trial} {choices : SourceChoices D}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)
    (w v : ℝ × ℝ) (nonempty : J.occupied.Nonempty)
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
    (hClock : ∀ q ∈ singleForkScheduledClockCell J w v, singleForkChartClock J w v q d = q.val)
    {c : ℕ} (B : NativeCut c (singleForkChartTree J).depth) (P : UnaryTail d c)
    (hC : C = B.withTail P) (hc : c = (singleForkChartTree J).depth ∨ c ∈ C.sideDepths)
    {q r : SingleForkExterior} (hq : q ∈ singleForkScheduledClockCell J w v)
    (hr : r ∈ singleForkScheduledClockCell J w v) (hqr : q.val ≤ r.val) :
    let R := responseScalarRow D
    let κ : Kernel (B.State 1) (B.State 1) := Kernel.id ∥ₖ
      Marked.rowFieldEndpointV3 R (varianceMap D q.val) (varianceMap D r.val)
    IsMarkovKernel κ ∧ chartEntranceLaw B P U R (singleForkChartScalarClock J w v r) =
      κ ∘ₘ chartEntranceLaw B P U R (singleForkChartScalarClock J w v q) := by
  intro R κ
  let T := singleForkChartTree J
  let S := singleForkChartClock J w v
  let L := singleForkChartScalarClock J w v
  let X (p : SingleForkExterior) := singleForkFinalSummand J (singleForkFinalFiberAt J w v p)
  have hStem : C.stem = B.stem := by
    change C.plug (finiteCascadeLinearTerminalTree d) = B.plug (finiteCascadeLinearTerminalTree c)
    rw [hC,B.withTail_plug,unary_ghost_eq]
  have transport {V Z : FiniteTerminalGenealogy T.depth} (e : V = Z) (f g : ℕ → Level)
      (h : ∀ i j : SpinAddress V, meetLevel f i j = meetLevel g i j) :
      ∀ i j : SpinAddress Z, meetLevel f i j = meetLevel g i j := by
    subst Z
    exact h
  have fixed (z : SingleForkExterior) (hz : z ∈ singleForkScheduledClockCell J w v) :
      (∀ i j : SpinAddress B.stem, meetLevel (S a) i j = meetLevel (S z) i j) ∧ S a c = S z c := by
    obtain ⟨hm,hDepth⟩ := singleForkChartStem_contacts_fixed J w v g nonempty ha hz
      unique C U h u hPath hSide
    refine ⟨transport hStem (S a) (S z) hm,?_⟩
    rcases hc with eq | hs
    · have h₁ : S a T.depth = 0 := (X a).history.original.schedule.2.2
      have h₂ : S z T.depth = 0 := (X z).history.original.schedule.2.2
      exact eq.symm ▸ h₁.trans h₂.symm
    · exact hDepth c hs
  obtain ⟨hqm,hqc⟩ := fixed q hq
  obtain ⟨hrm,hrc⟩ := fixed r hr
  let _ : Finite (SpinAddress B.stem) := spinAddress_finite B.stem
  let _ := Fintype.ofFinite (SpinAddress B.stem)
  let e := (Fintype.equivFin (SpinAddress B.stem)).symm
  obtain ⟨ghost⟩ := spinAddress_nonempty (finiteCascadeLinearTerminalTree c)
  have hRow : AdmissibleRow R := responseScalarRow_admissibleV5 D clock mass
  have mono := clock.2.2.2.2.1.monotone
  have h0 (z : SingleForkExterior) : L z 0 = 1 := by
    have hn : S z 0 = 1 := (X z).history.original.schedule.2.1
    exact (congrArg (varianceMap D) hn).trans clock.2.2.2.2.2.2.1
  have h1 (z : SingleForkExterior) : L z T.depth = 0 := by
    have hn : S z T.depth = 0 := (X z).history.original.schedule.2.2
    exact (congrArg (varianceMap D) hn).trans clock.2.2.2.2.2.1
  have anti (z : SingleForkExterior) : Antitone (L z) :=
    mono.comp_antitone (X z).history.original.schedule.1
  have hqd : L q d = varianceMap D q.val := congrArg (varianceMap D) (hClock q hq)
  have hrd : L r d = varianceMap D r.val := congrArg (varianceMap D) (hClock r hr)
  have hLeap : L q d ≤ L r d := by rw [hqd,hrd]; exact mono hqr
  have meas := chartEntranceLaw_transport B P U R hRow (L q) (L r) (anti q) (anti r)
    (h0 q) (h0 r) (h1 q) (h1 r) e ghost (congrArg (varianceMap D) (hqc.symm.trans hrc))
    (fun i j => congrArg (varianceMap D) ((hqm (e i) (e j)).symm.trans (hrm (e i) (e j)))) hLeap
  dsimp only at meas
  rw [hqd,hrd] at meas
  exact meas

end SKUpper.Route
