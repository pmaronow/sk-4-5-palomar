module
public import HeatCubicAssignment
public import ShortMixedStampedRun

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable {w : CompactWeights} [IsFiniteMeasure w.free] {A M : ℝ}
  {F G : Times → ℝ}

variable {l : List (X × ClockLevel)} {R : Route X}

theorem strict_slots {ν : Measure ClockLevel} (hU : Unused a T l) (hR : R∈routes a l T)
    (σ : Times) (ho : StrictAt (σ a) (T.retimeClocks σ)) :
    SlotsAE ν (fun τ => StrictAt (τ a) (T.retimeClocks τ)) R.freeSlots σ := by
  refine SlotsAE.if_invariant _ _ _ ho ?_
  intro p hp τ r ht
  have hq := freeSlots_disjoint hU hR hp
  have he := T.retime_congr_forkNodes (Function.update τ p r) τ (fun u hu =>
    Function.update_of_ne (show u≠p from fun e => hq (e ▸ Finset.mem_insert_of_mem hu)) _ _)
  rw [he,Function.update_of_ne (show a≠p from fun e => hq (e ▸ Finset.mem_insert_self _ _))]
  exact ht

theorem integrateSlots_zero (ν : Measure ClockLevel) (L : List ClockLevel) (σ : Times) :
    integrateSlots ν (fun _ => 0) L σ = 0 := by
  induction L generalizing σ with
  | nil => rfl
  | cons u L ih => simp only [integrateSlots,ih,integral_zero]

theorem no_order_zero (w : CompactWeights) (hU : Unused a T l) (hR : R∈routes a l T)
    (σ : Times) (ho : StrictAt (σ a) (T.retimeClocks σ))
    (h : ¬∃ τ : Times, StrictAt (τ a) (R.tree.retimeClocks τ))
    (f : CompactTree X → ℝ) :
    integrateSlots w.free (R.panel w f) R.freeSlots σ=0 := by
  rw [← integrateSlots_zero w.free R.freeSlots σ]
  apply SlotsAE.integrateSlots_congr
  apply SlotsAE.mono _ _ (strict_slots hU hR σ ho)
  intro τ ht
  rw [panel_eq w f hR τ ht,ite_eq_right (fun he => h ⟨τ,he⟩)]

end
end SKSharp.Heat.Placement
