module
public import MovingPrice

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

structure Pay {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (χ : Measure T) (F Z : T → Ω → ℝ) (C : ℝ) : Prop where
  inner : ∀ᵐ z ∂χ, Integrable (fun ω => F z ω*Z z ω) P
  cost : Majorant χ (fun z => ∫ ω, F z ω*Z z ω ∂P) C

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {χ : Measure T} [IsFiniteMeasure χ]
  {F G Z : T → Ω → ℝ} {B C A L : ℝ} {ι : Type*} {s : Finset ι} {Y : ι → T → Ω → ℝ}

namespace Pay

omit [IsProbabilityMeasure P] [IsFiniteMeasure χ] in
theorem add (h : Pay P χ F Z C) (h' : Pay P χ G Z B) :
    Pay P χ (fun z ω => F z ω+G z ω) Z (C+B) := by
  refine ⟨?_,(h.cost.add h'.cost).mono ?_⟩
  · filter_upwards [h.inner,h'.inner] with z hz hz'
    simp_rw [add_mul]
    exact hz.add hz'
  filter_upwards [h.inner,h'.inner] with z hz hz'
  simp_rw [add_mul]
  exact (integral_add hz hz').le

omit [IsProbabilityMeasure P] [IsFiniteMeasure χ] in
theorem scale (h : Pay P χ F Z C) (hb : 0 ≤ B) :
    Pay P χ (fun z ω => B*F z ω) Z (B*C) := by
  refine ⟨?_,?_⟩
  · filter_upwards [h.inner] with z hz
    simp_rw [mul_assoc]
    exact hz.const_mul B
  simp_rw [mul_assoc,integral_const_mul]
  exact h.cost.scale hb

omit [IsProbabilityMeasure P] [IsFiniteMeasure χ] in
theorem sum (h : ∀ i ∈ s, Pay P χ (Y i) Z C) :
    Pay P χ (fun z ω => ∑ i ∈ s, Y i z ω) Z (s.card*C) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    constructor
    · simp
    · simp only [zero_mul,integral_zero]
      exact ⟨fun _ => 0,by simp,by simp,.of_forall fun _ => ⟨le_rfl,le_rfl⟩⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [IsProbabilityMeasure P] [IsFiniteMeasure χ] in
theorem compare (h : Pay P χ F Z C)
    (hz : ∀ᵐ z ∂χ, 0 ≤ᵐ[P] Z z) (hg : ∀ᵐ z ∂χ, 0 ≤ᵐ[P] G z)
    (he : ∀ᵐ z ∂χ, G z ≤ᵐ[P] F z) :
    Majorant χ (fun z => ∫ ω, G z ω*Z z ω ∂P) C := by
  refine h.cost.mono ?_
  filter_upwards [h.inner,hz,hg,he] with z hi hz' hg' he'
  refine integral_mono_of_nonneg ?_ hi ?_
  · filter_upwards [hz',hg'] with ω hz₀ hg₀
    exact mul_nonneg hg₀ hz₀
  filter_upwards [hz',he'] with ω hz₀ he₀
  exact mul_le_mul_of_nonneg_right he₀ hz₀

omit [IsProbabilityMeasure P] [IsFiniteMeasure χ] in
theorem list (h : Pay P χ (fun _ _ => 1) Z C)
    (hy : ∀ i ∈ s, Pay P χ (Y i) Z C)
    (hz : ∀ᵐ z ∂χ, 0 ≤ᵐ[P] Z z) (hf : ∀ᵐ z ∂χ, 0 ≤ᵐ[P] F z) (hb : 0 ≤ B)
    (he : ∀ᵐ z ∂χ, ∀ᵐ ω ∂P, F z ω ≤ B*(1+∑ i ∈ s, Y i z ω)) :
    Majorant χ (fun z => ∫ ω, F z ω*Z z ω ∂P) (B*((1+s.card)*C)) := by
  rw [add_mul (1:ℝ),one_mul]
  exact ((h.add (sum hy)).scale hb).compare hz hf he

end Pay

end
end SKSharp.Moving
