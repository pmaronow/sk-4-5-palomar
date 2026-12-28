module
public import MovingCost

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

variable {Ω T : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {χ : Measure T}
  {H F G : T → Ω → ℝ} {A B c : ℝ}

lemma cond_square (hm : m ≤ m₀)
    {h f : Ω → ℝ} (hh : MemLp h ⊤ P) (hn : 0 ≤ᵐ[P] h)
    (ha : StronglyMeasurable[m] h) (hf : MemLp f ⊤ P) :
    (∫ ω, h ω * P[f | m] ω^2 ∂P) ≤ ∫ ω, h ω * f ω^2 ∂P := by
  have hs := Power.boundedPow hf 2
  have he : Integrable (fun x => ‖f x‖ ^ (2:ℝ)) P := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hs.integrable (show 1 ≤ (⊤:ENNReal) from le_top)
  have hj := _root_.Integrable.norm_condExp_rpow_le (m := m) (by norm_num : (1:ℝ) ≤ 2) he
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at hj
  rw [Delay.pull hm ha hh hs]
  refine integral_mono_of_nonneg (hn.mono fun _ h' => mul_nonneg h' (sq_nonneg _))
    ((hh.fun_mul (hs.condExp le_top)).integrable le_top) ?_
  filter_upwards [hn,hj] with ω hω hj'
  exact mul_le_mul_of_nonneg_left hj' hω

structure NormCost (P : Measure Ω) (χ : Measure T) (H F : T → Ω → ℝ) (A : ℝ) : Prop where
  bounded : ∀ᵐ z ∂χ, MemLp (H z) ⊤ P ∧ 0 ≤ᵐ[P] H z ∧ MemLp (F z) ⊤ P
  cost : Majorant χ (fun z => ∫ ω, H z ω * F z ω^2 ∂P) A

namespace NormCost

omit [IsProbabilityMeasure P] in
theorem enlarge (h : NormCost P χ H F A) (hab : A ≤ B) : NormCost P χ H F B :=
  ⟨h.bounded,h.cost.enlarge hab⟩

theorem project (h : NormCost P χ H F A) (m : T → MeasurableSpace Ω)
    (hm : ∀ᵐ z ∂χ, m z ≤ m₀ ∧ StronglyMeasurable[m z] (H z)) :
    NormCost P χ H (fun z => P[F z | m z]) A := by
  refine ⟨h.bounded.mono fun _ h' => ⟨h'.1,h'.2.1,h'.2.2.condExp le_top⟩,h.cost.mono ?_⟩
  filter_upwards [h.bounded,hm] with z hz h'
  exact cond_square h'.1 hz.1 hz.2.1 h'.2 hz.2.2

theorem mono (h : NormCost P χ H F A)
    (hg : ∀ᵐ z ∂χ, AEStronglyMeasurable (G z) P ∧ ∀ᵐ ω ∂P, |G z ω| ≤ |F z ω|) :
    NormCost P χ H G A := by
  refine ⟨?_,h.cost.mono ?_⟩
  · filter_upwards [h.bounded,hg] with z hz hh
    exact ⟨hz.1,hz.2.1,hz.2.2.mono hh.1 (by simpa only [Real.norm_eq_abs] using hh.2)⟩
  filter_upwards [h.bounded,hg] with z hz hh
  refine integral_mono_of_nonneg (hz.2.1.mono fun _ h' => mul_nonneg h' (sq_nonneg _))
    ((hz.1.fun_mul (Power.boundedPow hz.2.2 2)).integrable le_top) ?_
  filter_upwards [hz.2.1,hh.2] with ω hω h'
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr h') hω

omit [IsProbabilityMeasure P] in
theorem scale (h : NormCost P χ H F A) (c : ℝ) :
    NormCost P χ H (fun z ω => c*F z ω) (c^2*A) := by
  refine ⟨h.bounded.mono fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.const_mul c⟩,?_⟩
  simp_rw [mul_pow,mul_left_comm _ (c^2),integral_const_mul]
  exact h.cost.scale (sq_nonneg _)

end NormCost

end
end SKSharp.Moving
