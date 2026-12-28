module
public import MovingWeight

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

structure Curve {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → Ω → ℝ) (R M : ℝ → ℝ) : Prop where
  bound : StrictMono R
  mean : Monotone M
  mark : ∀ {a b : ℝ}, a < b → Delay.Mark P (fun ω => (F b ω-F a ω)^2) (R b-R a)
  second : ∀ {a b : ℝ}, a < b → (∫ ω, (F b ω-F a ω)^2 ∂P) ≤ M b-M a

variable {Ω T : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {H : T → Ω → ℝ} {Z : Ω → ℝ} {t : T → ℝ} {a b c L K C E : ℝ}

variable {F : ℝ → Ω → ℝ} {R M : ℝ → ℝ}

def square (P : Measure Ω) (H : T → Ω → ℝ) (F : ℝ → Ω → ℝ) (a b : ℝ) (z : T) :=
  ∫ ω, H z ω*(F b ω-F a ω)^2 ∂P

def moving (P : Measure Ω) (H : T → Ω → ℝ) (F : ℝ → Ω → ℝ)
    (t : T → ℝ) (a b : ℝ) :=
  (t ⁻¹' Ioc a b).indicator (fun z => square P H F a (t z) z)

lemma split_sq (u v w : ℝ) :
    (w-u)^2 ≤ 5/4*(w-v)^2+5*(v-u)^2 := by
  linarith only [sq_nonneg (w-v-4*(v-u))]

omit [IsProbabilityMeasure P] in
lemma square_nonneg {z : T} (hz : 0 ≤ᵐ[P] H z) (F : ℝ → Ω → ℝ) (a b : ℝ) :
    0 ≤ square P H F a b z :=
  integral_nonneg_of_ae (hz.mono fun _ he => mul_nonneg he (sq_nonneg _))

theorem Curve.split {z : T} (d : Curve P F R M) (hz : MemLp (H z) ⊤ P)
    (hn : 0 ≤ᵐ[P] H z) (hab : a < b) (hbc : b < c) :
    square P H F a c z ≤ 5/4 * square P H F b c z + 5 * square P H F a b z := by
  have h₀ := (hz.fun_mul (d.mark (hab.trans hbc)).bounded).integrable
    (show 1 ≤ (⊤:ENNReal) from le_top)
  have h₁ := (hz.fun_mul (d.mark hbc).bounded).integrable (show 1 ≤ (⊤:ENNReal) from le_top)
  have h₂ := (hz.fun_mul (d.mark hab).bounded).integrable (show 1 ≤ (⊤:ENNReal) from le_top)
  unfold square
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (h₁.const_mul (5/4)) (h₂.const_mul 5)]
  refine integral_mono_ae h₀ ((h₁.const_mul (5/4)).add (h₂.const_mul 5)) ?_
  filter_upwards [hn] with ω hw
  simpa only [mul_add,mul_left_comm (H z ω)] using
    mul_le_mul_of_nonneg_left (split_sq (F a ω) (F b ω) (F c ω)) hw

lemma Curve.uniform {z : T} (d : Curve P F R M) (hz : MemLp (H z) ⊤ P)
    (hn : 0 ≤ᵐ[P] H z) (hab : a < b) (hbc : b ≤ c) :
    square P H F a b z ≤ ∫ ω, H z ω*(R c-R a) ∂P := by
  refine integral_mono_ae ((hz.fun_mul (d.mark hab).bounded).integrable le_top)
    ((hz.integrable le_top).mul_const _) ?_
  filter_upwards [hn,(d.mark hab).range] with ω hw he
  exact mul_le_mul_of_nonneg_left
    (he.2.trans (sub_le_sub_right (d.bound.monotone hbc) _)) hw

theorem Curve.step {z : T} (d : Curve P F R M) (hz : MemLp (H z) ⊤ P)
    (hn : 0 ≤ᵐ[P] H z) (t : T → ℝ) (hab : a < b) (_hbc : b < c) :
    moving P H F t a c z ≤
      5/4*(moving P H F t a b z + moving P H F t b c z) +
        5*(t ⁻¹' Ioc b c).indicator (square P H F a b) z := by
  have aux (p q : ℝ) : 0 ≤ moving P H F t p q z := by
    unfold moving
    by_cases he : z ∈ t ⁻¹' Ioc p q
    · rw [Set.indicator_of_mem he]
      exact square_nonneg hn F p (t z)
    rw [Set.indicator_of_notMem he]
  unfold moving
  by_cases hz₀ : z ∈ t ⁻¹' Ioc a c
  · rw [Set.indicator_of_mem hz₀]
    rcases le_or_gt (t z) b with h|h
    · have hl : z ∈ t ⁻¹' Ioc a b := ⟨hz₀.1,h⟩
      have hr : z ∉ t ⁻¹' Ioc b c := fun he => (not_lt_of_ge h) he.1
      rw [Set.indicator_of_mem hl,Set.indicator_of_notMem hr,Set.indicator_of_notMem hr]
      linarith only [square_nonneg hn F a (t z)]
    have hl : z ∉ t ⁻¹' Ioc a b := fun he => (not_le_of_gt h) he.2
    have hr : z ∈ t ⁻¹' Ioc b c := ⟨h,hz₀.2⟩
    rw [Set.indicator_of_notMem hl,Set.indicator_of_mem hr,Set.indicator_of_mem hr,zero_add]
    exact d.split hz hn hab h
  rw [Set.indicator_of_notMem hz₀]
  refine add_nonneg (mul_nonneg (by norm_num) (add_nonneg (aux a b) (aux b c)))
    (mul_nonneg (by norm_num) ?_)
  by_cases he : z ∈ t ⁻¹' Ioc b c
  · rw [Set.indicator_of_mem he]
    exact square_nonneg hn F a b
  rw [Set.indicator_of_notMem he]

end
end SKSharp.Moving
