module
public import PlacementRoutes

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable {ν : Measure ClockLevel} [IsFiniteMeasure ν] {F G : Times → ℝ} {σ τ : Times}
  {s t : List ClockLevel}

def integrateSlots (ν : Measure ClockLevel) (F : Times → ℝ) : List ClockLevel → Times → ℝ
  | [], σ => F σ
  | u::us, σ => ∫ r, integrateSlots ν F us (Function.update σ u r) ∂ν

theorem integrateSlots_append (ν : Measure ClockLevel) (F : Times → ℝ) (s t : List ClockLevel) (σ : Times) :
    integrateSlots ν F (s++t) σ = integrateSlots ν (integrateSlots ν F t) s σ := by
  induction s generalizing σ with
  | nil => rfl
  | cons u us ih => simp only [List.cons_append,integrateSlots,ih]

theorem integrateSlots_factor (ν : Measure ClockLevel) (s : List ClockLevel)
    (A F : Times → ℝ) (h : ∀ u∈s, ∀ τ : Times, ∀ r, A (Function.update τ u r)=A τ)
    (σ : Times) : integrateSlots ν (fun τ => A τ*F τ) s σ = A σ * integrateSlots ν F s σ := by
  induction s generalizing σ with
  | nil => rfl
  | cons u us ih =>
    rw [integrateSlots,integrateSlots,← integral_const_mul]
    apply integral_congr_ae (.of_forall fun r => ?_)
    rw [ih (fun v hv => h v (List.mem_cons_of_mem _ hv)), h u (List.mem_cons_self ..)]

theorem Regular.integrateSlots (h : Regular F) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (s : List ClockLevel) : Regular (Placement.integrateSlots ν F s) := by
  induction s with
  | nil => exact h
  | cons u us ih =>
    obtain ⟨C,hC,hb⟩ := ih.bound
    have hI := (ih.meas.comp (measurable_update' (a := u))).stronglyMeasurable.integral_prod_right' (ν := ν)
    exact ⟨hI.measurable,C*ν.real univ,mul_nonneg hC measureReal_nonneg,fun σ =>
      norm_integral_le_of_norm_le_const (.of_forall fun _ => hb _)⟩

theorem integrateSlots_swap (h : Regular F) (huv : u ≠ v) (s : List ClockLevel) (σ : Times) :
    integrateSlots ν F (u::v::s) σ = integrateSlots ν F (v::u::s) σ := by
  have hr := h.integrateSlots ν s
  let f (p : ClockLevel × ClockLevel) := integrateSlots ν F s (Function.update (Function.update σ u p.1) v p.2)
  have hf : Measurable f := by
    refine hr.meas.comp ?_
    exact (measurable_update' (a := v)).comp (((measurable_update σ (a := u)).comp measurable_fst).prodMk measurable_snd)
  obtain ⟨C,_,hb⟩ := hr.bound
  have hi : Integrable f (ν.prod ν) := (integrable_const C).mono' hf.aestronglyMeasurable
    (.of_forall fun _ => hb _)
  simp only [integrateSlots]
  refine (integral_integral_swap (f := fun r z => f (r,z)) hi).trans ?_
  apply integral_congr_ae (.of_forall fun z => ?_)
  apply integral_congr_ae (.of_forall fun r => ?_)
  unfold f
  rw [Function.update_comm huv]

theorem integrateSlots_perm (h : Regular F) (hp : s.Perm t) (hs : s.Nodup) (σ : Times) :
    integrateSlots ν F s σ = integrateSlots ν F t σ := by
  induction hp generalizing σ with
  | nil => rfl
  | cons u _ ih =>
    simp only [integrateSlots]
    exact integral_congr_ae (.of_forall fun _ => ih (List.nodup_cons.mp hs).2 _)
  | swap u v s =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at hs
    exact integrateSlots_swap h hs.1.1 s σ
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ hs σ).trans (ih₂ (h₁.nodup_iff.mp hs) σ)

end
end SKSharp.Heat.Placement
