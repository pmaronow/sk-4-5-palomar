module
public import MovingPrice

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

structure Weight {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (χ : Measure T) (H : T → Ω → ℝ) (C E : ℝ) : Prop where
  main : 0 ≤ C
  error : 0 ≤ E
  bounded : ∀ᵐ z ∂χ, MemLp (H z) ⊤ P ∧ 0 ≤ᵐ[P] H z
  fixed : ∀ {Z : Ω → ℝ} {M : ℝ}, Delay.Mark P Z M →
    Majorant χ (fun z => ∫ ω, H z ω^2 * Z ω ∂P) (C*(∫ ω, Z ω ∂P) + E*M)

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {χ : Measure T} [IsFiniteMeasure χ]
  {H : T → Ω → ℝ} {Z : Ω → ℝ} {t : T → ℝ} {a b c L K M C E : ℝ}

lemma quadratic {s : ℝ} (hs : 0 < s) (x : ℝ) : x ≤ s*x^2+s⁻¹ := by
  apply le_of_mul_le_mul_left _ hs
  rw [mul_add,mul_inv_cancel₀ hs.ne']
  linarith only [sq_nonneg (s*x-1/2)]

lemma weighted_le {h : Ω → ℝ} (hh : MemLp h ⊤ P) (hz : Delay.Mark P Z M) (ha : 0 < a) :
    (∫ ω, h ω*Z ω ∂P) ≤ a*(∫ ω, h ω^2*Z ω ∂P) + a⁻¹*(∫ ω, Z ω ∂P) := by
  have hi := (hh.fun_mul hz.bounded).integrable (show 1 ≤ (⊤:ENNReal) from le_top)
  have hj := ((Power.boundedPow hh 2).fun_mul hz.bounded).integrable
    (show 1 ≤ (⊤:ENNReal) from le_top)
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hj.const_mul a)
    ((hz.bounded.integrable le_top).const_mul a⁻¹)]
  refine integral_mono_ae hi ((hj.const_mul a).add ((hz.bounded.integrable le_top).const_mul a⁻¹)) ?_
  filter_upwards [hz.range] with ω hω
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (quadratic ha _) hω.1

theorem Weight.restrict (h : Weight P χ H C E) (m : Delay.Marginal χ t L)
    (ht : Measurable t) (hab : a < b) (hz : Delay.Mark P Z M) :
    Majorant χ ((t ⁻¹' Ioc a b).indicator (fun z => ∫ ω, H z ω*Z ω ∂P))
      (√(b-a)*((C+L)*(∫ ω, Z ω ∂P)+E*M)) := by
  let s := √(b-a)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  let A := t ⁻¹' Ioc a b
  have hc := ((h.fixed hz).indicator A).scale hs.le
  have hd := Majorant.constant m ht hab.le (mul_nonneg (inv_nonneg.mpr hs.le) hz.nonneg)
  refine ((hc.add hd).mono ?_).enlarge ?_
  · filter_upwards [h.bounded] with z hh
    simp only [Pi.add_apply,A]
    by_cases h : z ∈ t ⁻¹' Ioc a b
    · simp only [Set.indicator_of_mem h]
      exact weighted_le hh.1 hz hs
    simp only [Set.indicator_of_notMem h,mul_zero,add_zero,le_refl]
  · change s*_+L*(b-a)*(s⁻¹*_ ) ≤ s*_
    nth_rw 1 [← Real.sq_sqrt (sub_nonneg.mpr hab.le)]
    change s*_+L*s^2*(s⁻¹*_) ≤ s*_
    exact le_of_eq (by field_simp; ring)

end
end SKSharp.Moving
