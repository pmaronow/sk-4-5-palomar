module
public import HeatCubicAssignment
public import HeatCubicTrialFamily
public import HeatCubicTrimBudget

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Placement
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree

variable {X : Type}

def panelAt (T : CompactTree X) (τ : Times) (σ : Times) : Times :=
  patchTimes T.forkNodes (Function.update σ 1 1) τ

theorem panelAt_measurable (T : CompactTree X) {Z : Type} [MeasurableSpace Z]
    (τ : Z → Times) (hτ : Measurable τ) :
    Measurable (fun z : Z×Times => panelAt T (τ z.1) z.2) := by
  unfold panelAt
  exact (measurable_patchTimes T.forkNodes).comp
    (((measurable_update' (a := (1:ClockLevel))).comp
      (measurable_snd.prodMk measurable_const)).prodMk (hτ.comp measurable_fst))

theorem panelAt_of_mem (T : CompactTree X) (τ σ : Times) {q : ClockLevel} (hq : q∈T.forkNodes) :
    panelAt T τ σ q=τ q := patchTimes_of_mem _ _ _ hq

theorem panelAt_of_nmem (T : CompactTree X) (τ σ : Times) {q : ClockLevel}
    (hq : q∉T.forkNodes) : panelAt T τ σ q=Function.update σ 1 1 q :=
  patchTimes_of_nmem _ _ _ hq

theorem panelAt_at_top (T : CompactTree X) (τ σ : Times) (h₁ : (1:ClockLevel)∉T.forkNodes) :
    panelAt T τ σ 1=1 := (panelAt_of_nmem _ _ _ h₁).trans (Function.update_self ..)

theorem panelAt_at_free (T : CompactTree X) (τ σ : Times) {q : ClockLevel}
    (hq : q∉T.forkNodes) (ht : q≠1) : panelAt T τ σ q=σ q :=
  (panelAt_of_nmem _ _ _ hq).trans (Function.update_of_ne ht ..)

theorem integrateSlots_panelAt (ν : Measure ClockLevel) (F : Times→ℝ)
    (T : CompactTree X) (l : List ClockLevel) (hl : ∀ q∈l,q∉T.forkNodes ∧ q≠1) (τ σ : Times) :
    integrateSlots ν (fun σ => F (panelAt T τ σ)) l σ =
      integrateSlots ν F l (panelAt T τ σ) := by
  unfold panelAt
  rw [integrateSlots_update ν (fun σ => F (patchTimes T.forkNodes σ τ)) l (fun h => (hl 1 h).2 rfl),
    integrateSlots_patch ν _ _ _ (fun q hq => (hl q hq).1)]

theorem near_slot_off_clock {L : List ClockLevel} {q : ClockLevel} {σ : Times}
    {x s r : ℝ} (hx : x∉nearAnySlot L σ s r) (hq : q∈L) {p : ClockLevel}
    (hp : |(p:ℝ)-(x+s)|≤r) : σ q≠p := by
  intro e
  exact hx ⟨q,hq,e ▸ hp⟩

theorem panelBeforeAll {a p : ClockLevel} {T : CompactTree X} {l : List (X×ClockLevel)}
    (hU : Unused a T l) {R : Route X} (hr : R∈routes a l T)
    (hTop : (1:ClockLevel)∉R.freeSlots) (hp : p∈T.forkNodes)
    {σ τ : Times} {x s r : ℝ} (hx : x∉nearAnySlot R.freeSlots σ s r)
    (hOld : ∀ q∈T.forkNodes,|(τ q:ℝ)-(x+s)|≤r) :
    ∀ q∈R.freeSlots, panelAt T τ σ q < panelAt T τ σ p →
      ∀ t∈T.forkNodes, panelAt T τ σ q<panelAt T τ σ t := by
  let σ' := Function.update σ 1 1
  have hL (q : ClockLevel) (hq : q∈R.freeSlots) : q∉T.forkNodes :=
    fun h => freeSlots_disjoint hU hr hq (Finset.mem_insert_of_mem h)
  have hNear : x∉nearAnySlot R.freeSlots σ' s r := by
    rintro ⟨q,hq,h⟩
    apply hx
    use q,hq
    have hq' : q≠1 := fun e => hTop (e ▸ hq)
    simpa only [σ',Function.update_of_ne hq'] using h
  intro q hq hf
  exact near_slot_before_entire σ' hL hNear (panelAt T τ σ) (fun _ hq => panelAt_of_nmem _ _ _ hq)
    (fun q hq => by rw [panelAt_of_mem _ _ _ hq]; exact hOld q hq) hp hq hf

end
end SKSharp.Heat.Placement
