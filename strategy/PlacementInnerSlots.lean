module
public import HeatCubicRunTransfer
public import MovingPrice

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable {ν : Measure ClockLevel} [IsFiniteMeasure ν] {F : Times → ℝ} {s t : List ClockLevel}

theorem slots_perm (hs : s.Nodup) (ht : t.Nodup) (h : t ⊆ s) :
    ∃ l, s.Perm (l++t) := by
  let l := s.filter (·∉t)
  have hn : (l++t).Nodup := List.nodup_append'.mpr ⟨hs.filter _,ht,by
    intro u hu
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp hu).2⟩
  refine ⟨l,(List.perm_ext_iff_of_nodup hs hn).mpr ?_⟩
  intro u
  simp only [List.mem_append,l,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun hu => (em (u∈t)).symm.imp_left fun e => ⟨hu,e⟩,fun hu => hu.elim And.left (fun e => h e)⟩

theorem integrateSlots_abs_le (hF : Regular F) (s : List ClockLevel) (σ : Times) :
    |integrateSlots ν F s σ| ≤ integrateSlots ν (fun τ => |F τ|) s σ := by
  induction s generalizing σ with
  | nil => exact le_rfl
  | cons u s ih =>
    simp only [integrateSlots]
    refine abs_integral_le_integral_abs.trans ?_
    exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (((regular_abs hF).integrateSlots ν s).integrable σ u) (.of_forall fun _ => ih _)

theorem integrateSlots_abs_fubini {Z : Type*} [MeasurableSpace Z] (χ : Measure Z) [IsFiniteMeasure χ]
    (s : List ClockLevel) (F : Z × Times → ℝ) (hF : Measurable F)
    {C : ℝ} (hC : 0≤C) (hB : ∀ z,‖F z‖≤C) (σ : Times) :
    (∫ x, |integrateSlots ν (fun τ => F (x,τ)) s σ| ∂χ) ≤
      integrateSlots ν (fun τ => ∫ x, |F (x,τ)| ∂χ) s σ := by
  have h (z) : ‖|F z|‖≤C := by simpa only [Real.norm_eq_abs,abs_abs] using hB z
  rw [← integrateSlots_fubini ν χ s (fun z => |F z|) hF.abs hC h σ]
  have hm := (measurable_integrateSlots_family ν s (fun z => |F z|) hF.abs).comp
    ((measurable_id (α := Z)).prodMk (measurable_const (a := σ)))
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (Integrable.of_bound hm.aestronglyMeasurable (ν.real univ^s.length*C) (.of_forall fun x =>
      integrateSlots_norm_le ν s (fun τ => |F (x,τ)|) hC (fun τ => h (x,τ)) σ)) ?_
  exact .of_forall fun x => integrateSlots_abs_le
    ⟨hF.comp (measurable_const.prodMk measurable_id),C,hC,fun τ => hB (x,τ)⟩ s σ

end
end SKSharp.Heat.Placement
