module
public import SX.Short.Statements.PrimitiveExpansion

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open scoped Classical Topology
open SKSharp.Heat SKSharp.Heat.Placement

private theorem atTime_eq_mem {β : ℝ} {r : SKSharp.Primitive.Row β}
    {o : SKSharp.Primitive.Order r} (T : SKSharp.Primitive.Template o)
    (x : SKSharp.Primitive.oldTimes o) (σ : Times) {q : ClockLevel}
    (hq : q ∈ T.tree.forkNodes) : T.atTime x σ q = T.lift x q := by
  unfold SKSharp.Primitive.Template.atTime rootPanelAt
  exact panelAt_of_mem _ _ _ hq

private theorem atTime_eq_nmem {β : ℝ} {r : SKSharp.Primitive.Row β}
    {o : SKSharp.Primitive.Order r} (T : SKSharp.Primitive.Template o)
    (x : SKSharp.Primitive.oldTimes o) (σ : Times) {q : ClockLevel}
    (hq : q ∉ T.tree.forkNodes) :
    T.atTime x σ q = Function.update (Function.update σ 0 0) 1 1 q := by
  unfold SKSharp.Primitive.Template.atTime rootPanelAt
  exact panelAt_of_nmem _ _ _ hq

private theorem atTime_update {β : ℝ} {r : SKSharp.Primitive.Row β}
    {o : SKSharp.Primitive.Order r} (T : SKSharp.Primitive.Template o)
    (x : SKSharp.Primitive.oldTimes o) (σ : Times) {u : ClockLevel}
    (h0 : u ≠ 0) (h1 : u ≠ 1) (hf : u ∉ T.tree.forkNodes) (ρ : ClockLevel) :
    T.atTime x (Function.update σ u ρ) = Function.update (T.atTime x σ) u ρ := by
  funext q
  by_cases hq : q = u
  · subst hq
    rw [atTime_eq_nmem T x _ hf]
    simp [h0, h1]
  · rw [Function.update_of_ne hq]
    by_cases hf' : q ∈ T.tree.forkNodes
    · rw [atTime_eq_mem T x _ hf', atTime_eq_mem T x _ hf']
    · rw [atTime_eq_nmem T x _ hf', atTime_eq_nmem T x _ hf']
      simp [Function.update_apply, hq]

private theorem freeSlot_good {β : ℝ} {r : SKSharp.Primitive.Row β}
    {o : SKSharp.Primitive.Order r} (T : SKSharp.Primitive.Template o)
    (R : SKSharp.Primitive.RouteOn o) (hR : R ∈ T.choices)
    {v : ClockLevel} (hv : v ∈ R.freeSlots) :
    v ≠ 0 ∧ v ≠ 1 ∧ v ∉ T.tree.forkNodes := by
  have hd := SKSharp.Heat.Placement.freeSlots_disjoint T.unused hR hv
  obtain ⟨z, hz, hzv⟩ := List.mem_map.mp ((SKSharp.Heat.Placement.freeSlots_sub hR).subset hv)
  refine ⟨fun e => hd (by rw [e]; exact Finset.mem_insert_self _ _),
    fun e => T.top z hz (hzv.trans e), fun h => hd (Finset.mem_insert_of_mem h)⟩

private theorem slotsAE_atTime {β : ℝ} {r : SKSharp.Primitive.Row β}
    {o : SKSharp.Primitive.Order r} (T : SKSharp.Primitive.Template o)
    (x : SKSharp.Primitive.oldTimes o) {ν : Measure ClockLevel} (P : Times → Prop)
    (us : List ClockLevel) :
    (∀ v ∈ us, v ≠ 0 ∧ v ≠ 1 ∧ v ∉ T.tree.forkNodes) →
      ∀ σ : Times, SlotsAE ν P us (T.atTime x σ) → SlotsAE ν (fun τ => P (T.atTime x τ)) us σ := by
  induction us with
  | nil => intro _ σ h; exact h
  | cons u us ih =>
    intro hus σ h
    have hu := hus u (List.mem_cons_self ..)
    have ht : ∀ v ∈ us, v ≠ 0 ∧ v ≠ 1 ∧ v ∉ T.tree.forkNodes :=
      fun v hv => hus v (List.mem_cons_of_mem _ hv)
    change ∀ᵐ ρ ∂ν, SlotsAE ν P us (Function.update (T.atTime x σ) u ρ) at h
    change ∀ᵐ ρ ∂ν, SlotsAE ν (fun τ => P (T.atTime x τ)) us (Function.update σ u ρ)
    filter_upwards [h] with ρ hρ
    exact ih ht (Function.update σ u ρ)
      (by rw [atTime_update T x σ hu.1 hu.2.1 hu.2.2]; exact hρ)

private theorem continuous_atTime {β : ℝ} {r : SKSharp.Primitive.Row β}
    {o : SKSharp.Primitive.Order r} (T : SKSharp.Primitive.Template o)
    (σ : Times) (q : ClockLevel) : Continuous fun x => T.atTime x σ q := by
  by_cases hf : q ∈ T.tree.forkNodes
  · have e : (fun x => T.atTime x σ q) = fun x => T.lift x q :=
      funext fun x => atTime_eq_mem T x σ hf
    rw [e]
    exact (continuous_apply q).comp T.clift
  · have e : (fun x => T.atTime x σ q) = fun _ => Function.update (Function.update σ 0 0) 1 1 q :=
      funext fun x => atTime_eq_nmem T x σ hf
    rw [e]
    exact continuous_const

private theorem read_tendsto {β : ℝ} {r : SKSharp.Primitive.Row β}
    {o : SKSharp.Primitive.Order r} (T : SKSharp.Primitive.Template o)
    (R : SKSharp.Primitive.RouteOn o) (G : SKSharp.Primitive.test o)
    (x0 : SKSharp.Primitive.oldTimes o) (τ : Times)
    (hL : Continuous (SKSharp.Primitive.Row.w r).left)
    (hR' : Continuous (SKSharp.Primitive.Row.w r).right)
    (hC : Continuous fun x => SKSharp.Primitive.terminal o G (R.tree.retimeClocks (T.atTime x τ)))
    (hs : ∀ d ∈ R.draws, d.Separated (T.atTime x0 τ)) :
    Tendsto (fun x => T.read R x G τ) (𝓝 x0) (𝓝 (T.read R x0 G τ)) := by
  have hf := SKSharp.Heat.Placement.Route.factor_tendsto R hL hR'
    (fun x => T.atTime x τ) (T.atTime x0 τ) (fun z => (continuous_atTime T τ z).tendsto x0) hs
  exact hf.mul (hC.tendsto x0)

public theorem PrimitiveContinuousIntegral : SKSharp.Primitive.ContinuousIntegralStatement := by
  unfold SKSharp.Primitive.ContinuousIntegralStatement
  intro β r o T R hRa hP hC
  unfold SKSharp.Primitive.ContinuousIntegral
  intro G hG
  unfold SKSharp.Primitive.PanelRegular at hP
  unfold SKSharp.Primitive.ContinuousTerminal at hC
  obtain ⟨hPG, -⟩ := hP
  obtain ⟨B, -, hB⟩ := hPG G hG
  have hRc : R ∈ T.choices := List.mem_of_mem_filter hRa
  have : IsFiniteMeasure (SKUpper.freeMeasure r.D) := by
    unfold SKUpper.freeMeasure
    infer_instance
  have hν : ∀ p : ClockLevel, SKUpper.freeMeasure r.D {p} = 0 :=
    fun p => SKSharp.actualFree_atomless r.clock r.mass p
  obtain ⟨hL, hR'⟩ := SKSharp.Heat.Placement.ofFree_continuous r.D.s hν
  have hc : ∀ d ∈ R.draws, d.Clean := SKSharp.Heat.Placement.Route.clean_draws T.unused R hRc
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  have hS := slotsAE_atTime T x0 (fun τ => ∀ d ∈ R.draws, d.Separated τ) R.freeSlots
    (fun v hv => freeSlot_good T R hRc hv) id
    (SKSharp.Heat.Placement.Route.slotsAE_separated hν R hc (T.atTime x0 id))
  show Tendsto (fun x => integrateSlots (SKUpper.freeMeasure r.D) (T.read R x G) R.freeSlots id)
    (𝓝 x0) (𝓝 (integrateSlots (SKUpper.freeMeasure r.D) (T.read R x0 G) R.freeSlots id))
  apply SKSharp.Heat.Placement.tendsto_integrateSlots R.freeSlots id
    (fun x => T.read R x G) (T.read R x0 G) B
  · intro x
    exact (hB x).1
  · intro x τ
    exact (hB x).2 τ
  · exact SKSharp.Heat.Placement.SlotsAE.mono R.freeSlots id hS
      (fun τ hτ => read_tendsto T R G x0 τ hL hR' (hC G hG τ) hτ)

end SKSharp.Short.Proofs
