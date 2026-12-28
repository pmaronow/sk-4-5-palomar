module
public import HeatCubicIntegratedBudget
public import HeatCubicPocket

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Placement
noncomputable section

open SKSharp.Heat.Cubic

def nearAnySlot (l : List ClockLevel) (σ : Times) (s h : ℝ) : Set ℝ :=
  {x | ∃ q ∈ l, |(σ q:ℝ)-(x+s)|≤h}

theorem nearAnySlot_eq (l : List ClockLevel) (σ : Times) (s h : ℝ) :
    nearAnySlot l σ s h =
      ⋃ q∈l.toFinset,Icc ((σ q:ℝ)-s-h) ((σ q:ℝ)-s+h) := by
  ext x
  simp only [nearAnySlot,Set.mem_ofPred_eq,mem_iUnion,List.mem_toFinset,exists_prop]
  exact exists_congr fun q => and_congr_right fun _ => by
    change x∈{x | q∈pocket (fun q : ClockLevel => (σ q:ℝ)) s h x} ↔ _
    rw [pocket_slice]

theorem nearAnySlot_measurable (l : List ClockLevel) (σ : Times) (s h : ℝ) :
    MeasurableSet (nearAnySlot l σ s h) := by
  rw [nearAnySlot_eq]
  exact Finset.measurableSet_biUnion _ fun q _ => measurableSet_Icc

theorem nearAnySlot_mass (l : List ClockLevel) (σ : Times) (s : ℝ) {h : ℝ} (hh : 0≤h)
    (χ : Measure ℝ) (hχ : χ≤volume) : χ.real (nearAnySlot l σ s h)≤2*h*l.length := by
  let E (q : ClockLevel) := Icc ((σ q:ℝ)-s-h) ((σ q:ℝ)-s+h)
  rw [nearAnySlot_eq]
  have h₁ : ∀ q,volume (E q)=ENNReal.ofReal (2*h) := by
    intro q
    unfold E
    rw [Real.volume_Icc]
    congr 1
    ring
  have h₂ : χ (⋃ q∈l.toFinset,E q)≤∑ q ∈ l.toFinset,volume (E q) :=
    (hχ _).trans (measure_biUnion_finset_le l.toFinset E)
  have hFin : (∑ q ∈ l.toFinset,volume (E q))≠∞ := by
    exact ENNReal.sum_ne_top.mpr (fun q _ => by rw [h₁]; exact ENNReal.ofReal_ne_top)
  calc
    _ ≤ (∑ q ∈ l.toFinset,volume (E q)).toReal := ENNReal.toReal_mono hFin h₂
    _ = 2*h*l.toFinset.card := by
      rw [ENNReal.toReal_sum (fun q _ => by rw [h₁]; exact ENNReal.ofReal_ne_top)]
      simp only [h₁,ENNReal.toReal_ofReal (by positivity : 0≤2*h),Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (List.toFinset_card_le l)) (by positivity)

theorem integrateSlots_near_charge (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (χ : Measure ℝ) [IsFiniteMeasure χ] (hχ : χ≤volume) (l : List ClockLevel) (σ : Times)
    {s h : ℝ} (hh : 0≤h) (F : ℝ × Times → ℝ) (hF : Measurable F) {M : ℝ} (hM : 0≤M)
    (hB : ∀ z,‖F z‖≤M) (P : Times → ℝ) (hP : Regular P) (hP₀ : ∀ σ,0≤P σ)
    (h₀ : ∀ z,0≤F z) (hDom : ∀ x σ, F (x,σ) ≤ (nearAnySlot l σ s h).indicator (fun _ => P σ) x) :
    (∫ x,integrateSlots ν (fun σ => F (x,σ)) l σ ∂χ) ≤
      (2*h*l.length)*integrateSlots ν P l σ := by
  rw [integrateSlots_fubini ν χ l F hF hM hB,
    ← integrateSlots_factor ν l (fun _ => 2*h*l.length) P (fun _ _ _ _ => rfl)]
  refine integrateSlots_mono ν l _ _ (fun σ => integral_nonneg fun x => h₀ (x,σ))
    (regular_mul (regular_const _) hP) (fun σ => ?_) _
  have hSet := nearAnySlot_measurable l σ s h
  have h' := integral_mono_of_nonneg (μ := χ) (.of_forall fun x => h₀ (x,σ))
    ((integrable_const (P σ)).indicator hSet) (.of_forall fun x => hDom x σ)
  rw [integral_indicator hSet,integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (nearAnySlot_mass l σ s hh χ hχ) (hP₀ σ))

end
end SKSharp.Heat.Placement
