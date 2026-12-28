module
public import HeatCubicSlotCharge

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace SKSharp.Heat.Placement
noncomputable section

variable {I : Type*}

theorem regular_finsetSum (A : Finset I) (F : I → Times → ℝ) (h : ∀ i∈A,Regular (F i)) :
    Regular (fun σ => ∑ i∈A,F i σ) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Regular.zero : Regular fun _ => 0)
  | insert i A hi ih =>
    have e : (fun σ => ∑ j∈insert i A,F j σ)=(fun σ => F i σ+∑ j∈A,F j σ) := by
      funext σ
      rw [Finset.sum_insert hi]
    rw [e]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem regular_mul {F G : Times→ℝ} (hF : Regular F) (hG : Regular G) : Regular (fun σ => F σ*G σ) := by
  obtain ⟨C,hC,hC'⟩ := hF.bound
  obtain ⟨E,hE,hE'⟩ := hG.bound
  exact ⟨hF.meas.mul hG.meas,C*E,mul_nonneg hC hE,fun σ => by
    rw [norm_mul]
    exact mul_le_mul (hC' σ) (hE' σ) (norm_nonneg _) hC⟩

theorem regular_sqrt {F : Times→ℝ} (hF : Regular F) : Regular (fun σ => Real.sqrt (F σ)) := by
  obtain ⟨C,_,hC'⟩ := hF.bound
  exact ⟨hF.meas.sqrt,Real.sqrt C,Real.sqrt_nonneg _,fun σ => by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    exact ((le_abs_self (F σ)).trans (by simpa only [Real.norm_eq_abs] using hC' σ))⟩

theorem regular_const (C : ℝ) : Regular (fun _ => C) :=
  ⟨measurable_const,‖C‖,norm_nonneg _,fun _ => le_rfl⟩

theorem integrateSlots_finsetSum (ν : Measure ClockLevel) [IsFiniteMeasure ν] (l : List ClockLevel)
    (A : Finset I) (F : I → Times → ℝ) (hF : ∀ i∈A,Regular (F i)) (σ : Times) :
    integrateSlots ν (fun σ => ∑ i∈A,F i σ) l σ=∑ i∈A,integrateSlots ν (F i) l σ := by
  induction l generalizing σ with
  | nil => rfl
  | cons u l ih =>
    simp only [integrateSlots]
    simp_rw [ih]
    exact integral_finsetSum _ (fun i hi => ((hF i hi).integrateSlots ν l).integrable σ u)

theorem integrateSlots_add (ν : Measure ClockLevel) [IsFiniteMeasure ν] (l : List ClockLevel)
    (F G : Times → ℝ) (hF : Regular F) (hG : Regular G) (σ : Times) :
    integrateSlots ν (fun σ => F σ+G σ) l σ =
      integrateSlots ν F l σ+integrateSlots ν G l σ := by
  induction l generalizing σ with
  | nil => rfl
  | cons u l ih =>
    simp only [integrateSlots]
    simp_rw [ih]
    exact integral_add ((hF.integrateSlots ν l).integrable σ u) ((hG.integrateSlots ν l).integrable σ u)

end
end SKSharp.Heat.Placement
