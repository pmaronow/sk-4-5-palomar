module
public import MovingWeight

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

structure Cost {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (χ : Measure T) (F : T → Ω → ℝ) (C E : ℝ) : Prop where
  main : 0 ≤ C
  error : 0 ≤ E
  bounded : ∀ᵐ z ∂χ, MemLp (F z) ⊤ P ∧ 0 ≤ᵐ[P] F z
  fixed : ∀ {Z : Ω → ℝ} {M : ℝ}, Delay.Mark P Z M →
    Majorant χ (fun z => ∫ ω, F z ω * Z ω ∂P) (C*(∫ ω, Z ω ∂P) + E*M)

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {χ : Measure T} [IsFiniteMeasure χ]
  {F G H : T → Ω → ℝ} {A B C E d : ℝ}

namespace Cost

omit [IsProbabilityMeasure P] [IsFiniteMeasure χ] in
theorem enlarge (h : Cost P χ F C E) (hc : C ≤ A) (he : E ≤ B) : Cost P χ F A B := by
  refine ⟨h.main.trans hc,h.error.trans he,h.bounded,fun hz => (h.fixed hz).enlarge ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right hc hz.nonneg) (mul_le_mul_of_nonneg_right he hz.pos.le)

theorem one (hχ : χ.real univ ≤ 1) : Cost P χ (fun _ _ => 1) 1 0 := by
  refine ⟨zero_le_one,le_rfl,.of_forall fun _ => ⟨memLp_const _,.of_forall fun _ => zero_le_one⟩,?_⟩
  intro Z M hz
  simp only [one_mul,zero_mul,add_zero]
  refine ⟨_,integrable_const _,?_,.of_forall fun _ => ⟨hz.nonneg,le_rfl⟩⟩
  rw [integral_const,smul_eq_mul]
  exact mul_le_of_le_one_left hz.nonneg hχ

omit [IsFiniteMeasure χ] in
theorem mono (h : Cost P χ F C E)
    (hb : ∀ᵐ z ∂χ, MemLp (G z) ⊤ P ∧ 0 ≤ᵐ[P] G z ∧ G z ≤ᵐ[P] F z) :
    Cost P χ G C E := by
  refine ⟨h.main,h.error,hb.mono fun _ hh => ⟨hh.1,hh.2.1⟩,?_⟩
  intro Z M hz
  apply (h.fixed hz).mono
  filter_upwards [hb,h.bounded] with z hg hf
  refine integral_mono_ae ((hg.1.fun_mul hz.bounded).integrable le_top)
    ((hf.1.fun_mul hz.bounded).integrable le_top) ?_
  filter_upwards [hg.2.2,hz.range] with ω hω hn
  exact mul_le_mul_of_nonneg_right hω hn.1

omit [IsFiniteMeasure χ] in
theorem toWeight (h : Cost P χ F C E)
    (hb : ∀ᵐ z ∂χ, MemLp (H z) ⊤ P ∧ 0 ≤ᵐ[P] H z ∧ ∀ᵐ ω ∂P, H z ω^2 ≤ F z ω) :
    Weight P χ H C E := by
  have h' : Cost P χ (fun z ω => H z ω^2) C E :=
    h.mono <| hb.mono fun _ hh =>
      ⟨Power.boundedPow hh.1 2,.of_forall fun _ => sq_nonneg _,hh.2.2⟩
  exact ⟨h.main,h.error,hb.mono fun _ hh => ⟨hh.1,hh.2.1⟩,h'.fixed⟩

omit [IsFiniteMeasure χ] in
theorem add (h : Cost P χ F C E) (k : Cost P χ G A B) :
    Cost P χ (fun z ω => F z ω + G z ω) (C+A) (E+B) := by
  refine ⟨add_nonneg h.main k.main,add_nonneg h.error k.error,?_,?_⟩
  · filter_upwards [h.bounded,k.bounded] with z h₁ h₂
    refine ⟨h₁.1.add h₂.1,?_⟩
    filter_upwards [h₁.2,h₂.2] with ω i j
    exact add_nonneg i j
  intro Z M hz
  refine (((h.fixed hz).add (k.fixed hz)).mono ?_).enlarge (le_of_eq (by ring))
  filter_upwards [h.bounded,k.bounded] with z h₁ h₂
  simp only [add_mul,Pi.add_apply]
  exact (integral_add ((h₁.1.fun_mul hz.bounded).integrable le_top)
    ((h₂.1.fun_mul hz.bounded).integrable le_top)).le

omit [IsProbabilityMeasure P] [IsFiniteMeasure χ] in
theorem scale (h : Cost P χ F C E) (hd : 0 ≤ d) :
    Cost P χ (fun z ω => d * F z ω) (d*C) (d*E) := by
  refine ⟨mul_nonneg hd h.main,mul_nonneg hd h.error,?_,?_⟩
  · filter_upwards [h.bounded] with z hh
    exact ⟨hh.1.const_mul d,hh.2.mono fun _ i => mul_nonneg hd i⟩
  intro Z M hz
  simp_rw [mul_assoc,integral_const_mul]
  simpa only [mul_add] using (h.fixed hz).scale hd

end Cost

end
end SKSharp.Moving
