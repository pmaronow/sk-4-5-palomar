module
public import PlacementProduct

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace SKSharp.Heat.Placement
noncomputable section

variable {Z : Type*} [MeasurableSpace Z]

theorem integrateSlots_norm_le (ν : Measure ClockLevel) [IsFiniteMeasure ν] (l : List ClockLevel)
    (F : Times → ℝ) {C : ℝ} (_hC : 0≤C) (hF : ∀ σ,‖F σ‖≤C) (σ : Times) :
    ‖integrateSlots ν F l σ‖≤ν.real univ^l.length*C := by
  induction l generalizing σ with
  | nil => simpa only [integrateSlots,List.length_nil,pow_zero,one_mul] using hF σ
  | cons u l ih =>
    rw [integrateSlots,List.length_cons]
    refine (norm_integral_le_of_norm_le_const (μ := ν) (.of_forall fun r => ih (Function.update σ u r))).trans_eq ?_
    ring

theorem measurable_integrateSlots_family (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (l : List ClockLevel) (F : Z × Times → ℝ) (hF : Measurable F) :
    Measurable (fun z : Z × Times => integrateSlots ν (fun τ => F (z.1,τ)) l z.2) := by
  induction l with
  | nil => exact hF
  | cons u l ih =>
    let g (z : (Z×Times)×ClockLevel) := (z.1.1,Function.update z.1.2 u z.2)
    have hg : Measurable g :=
      measurable_fst.fst.prodMk ((measurable_update' (a := u)).comp (measurable_fst.snd.prodMk measurable_snd))
    exact (ih.comp hg).stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 1300000 in
theorem integrateSlots_fubini (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (χ : Measure Z) [IsFiniteMeasure χ] (l : List ClockLevel) (F : Z × Times → ℝ)
    (hF : Measurable F) {C : ℝ} (hC : 0≤C) (hB : ∀ z,‖F z‖≤C) (σ : Times) :
    (∫ x,integrateSlots ν (fun τ => F (x,τ)) l σ ∂χ)=
      integrateSlots ν (fun τ => ∫ x,F (x,τ) ∂χ) l σ := by
  induction l generalizing σ with
  | nil => rfl
  | cons u l ih =>
    let f (x : Z) (r : ClockLevel) := integrateSlots ν (fun τ => F (x,τ)) l (Function.update σ u r)
    have hf : Measurable (Function.uncurry f) :=
      (measurable_integrateSlots_family ν l F hF).comp (measurable_fst.prodMk ((measurable_update σ (a := u)).comp measurable_snd))
    have hi : Integrable (Function.uncurry f) (χ.prod ν) := Integrable.of_bound hf.aestronglyMeasurable _
      (.of_forall fun z => integrateSlots_norm_le ν l _ hC (fun τ => hB (z.1,τ)) (Function.update σ u z.2))
    change (∫ x,∫ r,f x r ∂ν ∂χ)=_
    rw [integral_integral_swap hi]
    exact integral_congr_ae (.of_forall fun r => ih (Function.update σ u r))

end
end SKSharp.Heat.Placement
