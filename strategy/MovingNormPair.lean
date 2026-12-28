module
public import MovingNorm

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

variable {Ω T : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {χ : Measure T}
  {H F G : T → Ω → ℝ} {A B c : ℝ}

namespace NormCost

theorem joint (h : NormCost P χ H F A) (h' : NormCost P χ H G B)
    {J : T → Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hj : ∀ᵐ z ∂χ, ∀ᵐ ω ∂P, J z ω ∈ Icc (0:ℝ) (a * F z ω^2 + b * G z ω^2)) :
    Majorant χ (fun z => ∫ ω, H z ω * J z ω ∂P) (a*A + b*B) := by
  apply ((h.cost.scale ha).add (h'.cost.scale hb)).mono
  filter_upwards [h.bounded,h'.bounded,hj] with z hf hg hi
  have hf' := ((hf.1.fun_mul (Power.boundedPow hf.2.2 2)).integrable
    (show 1 ≤ (⊤:ENNReal) from le_top)).const_mul a
  have hg' := ((hg.1.fun_mul (Power.boundedPow hg.2.2 2)).integrable
    (show 1 ≤ (⊤:ENNReal) from le_top)).const_mul b
  rw [Pi.add_apply,← integral_const_mul,← integral_const_mul,← integral_add hf' hg']
  refine integral_mono_of_nonneg ((hf.2.1.and hi).mono fun _ hh =>
    mul_nonneg hh.1 hh.2.1) (hf'.add hg') ?_
  filter_upwards [hf.2.1,hi] with ω hn hω
  exact (mul_le_mul_of_nonneg_left hω.2 hn).trans_eq (by ring)

theorem sub (h : NormCost P χ H F A) (h' : NormCost P χ H G B) :
    NormCost P χ H (fun z ω => F z ω - G z ω) (2*A+2*B) := by
  refine ⟨?_,h.joint h' (by norm_num) (by norm_num) ?_⟩
  · filter_upwards [h.bounded,h'.bounded] with z hf hg
    exact ⟨hf.1,hf.2.1,hf.2.2.sub hg.2.2⟩
  filter_upwards with z
  filter_upwards with ω
  exact ⟨sq_nonneg _,by linarith only [sq_nonneg (F z ω+G z ω)]⟩

theorem pair (h : NormCost P χ H F A) (h' : NormCost P χ H G B) {a : ℝ} (ha : 0 < a) :
    Majorant χ (fun z => ∫ ω, H z ω * (|F z ω| * |G z ω|) ∂P) (a*A + a⁻¹*B) := by
  refine h.joint h' ha.le (inv_nonneg.mpr ha.le) ?_
  filter_upwards with z
  filter_upwards with ω
  refine ⟨by positivity,?_⟩
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add,← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne']
  have h₀ := sq_nonneg (a * |F z ω|-|G z ω|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at h₀
  linarith only [h₀,mul_nonneg ha.le (mul_nonneg (abs_nonneg (F z ω)) (abs_nonneg (G z ω)))]

end NormCost

end
end SKSharp.Moving
