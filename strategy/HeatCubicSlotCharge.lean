module
public import HeatCubicSlotFubini
public import EnergyArmIntegral

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace SKSharp.Heat.Placement
noncomputable section

theorem integrateSlots_nonneg (ν : Measure ClockLevel) (l : List ClockLevel) (F : Times → ℝ)
    (hF : ∀ σ,0≤F σ) (σ : Times) : 0 ≤ integrateSlots ν F l σ := by
  induction l generalizing σ with
  | nil => exact hF σ
  | cons u l ih => exact integral_nonneg fun r => ih (Function.update σ u r)

theorem integrateSlots_mono (ν : Measure ClockLevel) [IsFiniteMeasure ν] (l : List ClockLevel)
    (F G : Times → ℝ) (hF : ∀ σ,0≤F σ) (hG : Regular G) (h : ∀ σ,F σ≤G σ) (σ : Times) :
    integrateSlots ν F l σ ≤ integrateSlots ν G l σ := by
  induction l generalizing σ with
  | nil => exact h σ
  | cons u l ih =>
    apply integral_mono_of_nonneg (.of_forall fun r => integrateSlots_nonneg ν l F hF (Function.update σ u r))
      ((hG.integrateSlots ν l).integrable σ u)
    exact .of_forall fun r => ih (Function.update σ u r)

theorem integrateSlots_skip_slot (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (l : List ClockLevel) (q : ClockLevel) (hq : q∉l) (f : ClockLevel → ℝ) (σ : Times) :
    integrateSlots ν (fun τ => f (τ q)) l σ=ν.real univ^l.length*f (σ q) := by
  induction l generalizing σ with
  | nil => simp only [integrateSlots,List.length_nil,pow_zero,one_mul]
  | cons u l ih =>
    obtain ⟨hu,hl⟩ : q≠u ∧ q∉l := by simpa only [List.mem_cons,not_or] using hq
    simp only [integrateSlots,ih hl,Function.update_of_ne hu,integral_const,smul_eq_mul,List.length_cons]
    ring

theorem integrateSlots_pay_slot (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hm : ν.real univ≤1)
    (l : List ClockLevel) (hl : l.Nodup) (q : ClockLevel) (hq : q∈l)
    (f : ClockLevel → ℝ) (hf : ∀ r,0≤f r) (_hi : Integrable f ν) (σ : Times) :
    integrateSlots ν (fun τ => f (τ q)) l σ≤∫ r,f r ∂ν := by
  induction l generalizing σ with
  | nil => exact False.elim (List.not_mem_nil hq)
  | cons u l ih =>
    obtain ⟨hu,hl'⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hq with rfl|hq
    · simp only [integrateSlots,integrateSlots_skip_slot ν l _ hu f,Function.update_self,integral_const_mul]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ measureReal_nonneg hm) (integral_nonneg hf)).trans_eq (one_mul _)
    · apply (integral_mono_of_nonneg (.of_forall fun r => integrateSlots_nonneg ν l _ (fun a => hf (a q)) (Function.update σ u r))
          (integrable_const (∫ r,f r ∂ν)) (.of_forall fun r => ih hl' hq (Function.update σ u r))).trans
      rw [integral_const,smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hm (integral_nonneg hf)).trans_eq (one_mul _)

theorem integrateSlots_sqrt_product (ν : Measure ClockLevel) [IsFiniteMeasure ν] (l : List ClockLevel)
    (F G : Times → ℝ) (hF : Regular F) (hG : Regular G) (hF₀ : ∀ σ,0≤F σ) (hG₀ : ∀ σ,0≤G σ)
    (σ : Times) :
    integrateSlots ν (fun τ => Real.sqrt (F τ)*Real.sqrt (G τ)) l σ≤
      Real.sqrt (integrateSlots ν F l σ)*Real.sqrt (integrateSlots ν G l σ) := by
  induction l generalizing σ with
  | nil => exact le_rfl
  | cons u l ih =>
    let f (r : ClockLevel) := integrateSlots ν F l (Function.update σ u r)
    let g (r : ClockLevel) := integrateSlots ν G l (Function.update σ u r)
    let H (r : ClockLevel) := integrateSlots ν (fun τ => Real.sqrt (F τ)*Real.sqrt (G τ)) l (Function.update σ u r)
    have hI := SKSharp.Energy.integral_abs_le_sqrt_mul (μ := ν) (f := H)
      ((hF.integrateSlots ν l).integrable σ u) ((hG.integrateSlots ν l).integrable σ u)
      (.of_forall fun r => integrateSlots_nonneg ν l F hF₀ (Function.update σ u r))
      (.of_forall fun r => integrateSlots_nonneg ν l G hG₀ (Function.update σ u r)) (.of_forall fun r => ?_)
    · change (∫ r,H r ∂ν)≤Real.sqrt (∫ r,f r ∂ν)*Real.sqrt (∫ r,g r ∂ν)
      have hnon (r : ClockLevel) : 0≤H r := integrateSlots_nonneg ν l _
        (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Function.update σ u r)
      simpa only [abs_of_nonneg (hnon _)] using hI
    · rw [abs_of_nonneg (integrateSlots_nonneg ν l _
        (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Function.update σ u r))]
      exact ih (Function.update σ u r)

end
end SKSharp.Heat.Placement
