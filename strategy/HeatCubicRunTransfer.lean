module
public import HeatCubicPanelIntegrate
public import PlacementCount

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace SKSharp.Heat.Placement
noncomputable section

theorem integrateSlots_update (ν : Measure ClockLevel) (F : Times → ℝ) (l : List ClockLevel)
    {p : ClockLevel} (hp : p∉l) (r : ClockLevel) (σ : Times) :
    integrateSlots ν (fun τ => F (Function.update τ p r)) l σ =
      integrateSlots ν F l (Function.update σ p r) := by
  induction l generalizing σ with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨hpu,hpl⟩ : p≠u ∧ p∉l := by simpa only [List.mem_cons,not_or] using hp
    simp only [integrateSlots]
    apply integral_congr_ae (.of_forall fun q => ?_)
    rw [ih hpl,Function.update_comm hpu]

theorem regular_update {F : Times→ℝ} (hF : Regular F) (p r : ClockLevel) :
    Regular (fun σ => F (Function.update σ p r)) := by
  obtain ⟨C,hC,hB⟩ := hF.bound
  exact ⟨hF.meas.comp ((measurable_update' (a := p)).comp (measurable_id.prodMk measurable_const)),
    C,hC,fun σ => hB _⟩

theorem regular_abs {F : Times→ℝ} (hF : Regular F) : Regular (fun σ => |F σ|) := by
  obtain ⟨C,hC,hB⟩ := hF.bound
  exact ⟨hF.meas.abs,C,hC,fun σ => by simpa only [Real.norm_eq_abs,abs_abs] using hB σ⟩

theorem regular_sub {F G : Times→ℝ} (hF : Regular F) (hG : Regular G) :
    Regular (fun σ => F σ-G σ) := by
  obtain ⟨C,hC,hB⟩ := hF.bound
  obtain ⟨E,hE,hD⟩ := hG.bound
  exact ⟨hF.meas.sub hG.meas,C+E,add_nonneg hC hE,fun σ => (norm_sub_le _ _).trans (add_le_add (hB σ) (hD σ))⟩

theorem integrateSlots_abs_difference (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (l : List ClockLevel) (F G : Times→ℝ) (hF : Regular F) (hG : Regular G) (σ : Times) :
    |integrateSlots ν F l σ-integrateSlots ν G l σ| ≤ integrateSlots ν (fun τ => |F τ-G τ|) l σ := by
  induction l generalizing σ with
  | nil => exact le_rfl
  | cons u l ih =>
    simp only [integrateSlots]
    rw [← integral_sub ((hF.integrateSlots ν l).integrable σ u) ((hG.integrateSlots ν l).integrable σ u)]
    refine abs_integral_le_integral_abs.trans ?_
    exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (((regular_abs (regular_sub hF hG)).integrateSlots ν l).integrable σ u)
      (.of_forall fun r => ih (Function.update σ u r))

private theorem list_map_sum_abs_difference {Y : Type} (l : List Y) (f g h : Y → ℝ)
    (hp : ∀ r∈l,|f r-g r|≤h r) : |(l.map f).sum-(l.map g).sum|≤(l.map h).sum := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil,sub_self,abs_zero,le_rfl]
  | cons r l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hp r List.mem_cons_self) (ih fun q hq => hp q (List.mem_cons_of_mem _ hq)))

set_option maxHeartbeats 1400000 in
theorem run_retime_panel_difference {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    {A M C : ℝ} (hw : w.Bounded A M) (hL : Measurable w.left) (hR : Measurable w.right)
    (a : ClockLevel) (T : CompactTree X) (l : List (X×ClockLevel)) (hU : Unused a T l)
    (f : CompactTree X → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f)) (hC : 0≤C) (hF : ∀ V,‖f V‖≤C)
    (σ : Times) {p : ClockLevel} (hp : p∈T.forkNodes) (r : ClockLevel) :
    let τ := Function.update σ p r
    |(T.retimeClocks τ).run w (τ a) (l.map Prod.fst) f-(T.retimeClocks σ).run w (σ a) (l.map Prod.fst) f| ≤
      ((routes a l T).map (fun R => integrateSlots w.free
        (fun y => |R.panel w f (Function.update y p r)-R.panel w f y|) R.freeSlots σ)).sum := by
  intro τ
  rw [run_panels hw hL hR hf hC hF hU τ,run_panels hw hL hR hf hC hF hU σ]
  apply list_map_sum_abs_difference
  intro R hR'
  have hNo : p∉R.freeSlots := by
    intro hP
    obtain ⟨z,hz,he⟩ := List.mem_map.mp ((freeSlots_sub hR').subset hP)
    exact (hU.2 z hz).2 (he ▸ hp)
  let P : Times → ℝ := R.panel w f
  have hReg := R.regular_panel hw hL hR hf hC hF hR'
  have e := integrateSlots_update w.free P R.freeSlots hNo r σ
  change |integrateSlots w.free P R.freeSlots τ-integrateSlots w.free P R.freeSlots σ|≤_
  rw [←e]
  exact integrateSlots_abs_difference w.free R.freeSlots _ _ (regular_update hReg p r) hReg σ

end
end SKSharp.Heat.Placement
