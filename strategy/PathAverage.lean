module
public import PathLp

@[expose] public section

open MeasureTheory Set
namespace SKSharp.MomentBound
noncomputable section

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω}
  [IsProbabilityMeasure P] {χ : Measure T} [IsFiniteMeasure χ] {p : ℕ} {B : ℝ}

lemma jensen {F : T → ℝ} (hm : χ.real univ ≤ 1)
    (hf : Integrable F χ) (hi : Integrable (fun z => |F z|^p) χ) (hp : 0 < p) :
    |∫ z, F z ∂χ|^p ≤ ∫ z, |F z|^p ∂χ := by
  cases p with
  | zero => omega
  | succ n =>
    let A := ∫ z, |F z| ∂χ
    have ha : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
    have hu := integral_mono (hf.abs.const_mul (((n:ℝ)+1)*A^n))
      ((integrable_const (n*A^(n+1))).add hi)
      (fun z => Prefix.young n ha (abs_nonneg (F z)))
    rw [integral_add' (integrable_const _) hi,integral_const,smul_eq_mul,integral_const_mul] at hu
    have hv := mul_le_of_le_one_left (by positivity : 0 ≤ (n:ℝ)*A^(n+1)) hm
    refine (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs (n+1)).trans ?_
    change A^(n+1) ≤ _
    change ((n:ℝ)+1)*A^n*A ≤ _ at hu
    simp only [pow_succ A] at hu hv ⊢
    linarith only [hu,hv]

omit [IsProbabilityMeasure P] in
lemma finitePow {F : T → ℝ} (hf : MemLp F ⊤ χ) (n : ℕ) :
    MemLp (fun z => F z^n) ⊤ χ := by
  induction n with
  | zero => simpa using memLp_const (μ := χ) (p := ⊤) (1:ℝ)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.fun_mul hf

theorem integrate {F : T → Ω → ℝ} (hm : χ.real univ ≤ 1) (hp : 0 < p)
    (hf : MemLp (Function.uncurry F) ⊤ (χ.prod P))
    (hb : 0 ≤ B) (he : ∀ᵐ z ∂χ, MomentBound P p (F z) B) :
    MomentBound P p (fun ω => ∫ z, F z ω ∂χ) B := by
  have hg := Delay.average_bounded hf
  refine ⟨hg,hb,?_⟩
  have hi : Integrable (Function.uncurry (fun z ω => |F z ω|^p)) (χ.prod P) :=
    (finitePow hf.abs _).integrable le_top
  have hu := integral_mono_ae hi.integral_prod_left (integrable_const (μ := χ) (B^p))
    (he.mono fun _ h => h.bound)
  simp only [Function.uncurry] at hu
  rw [integral_const,smul_eq_mul,integral_integral_swap hi] at hu
  refine le_trans ?_ (hu.trans (mul_le_of_le_one_left (pow_nonneg hb _) hm))
  refine integral_mono_ae ((Power.boundedPow hg.abs _).integrable le_top) hi.integral_prod_right ?_
  filter_upwards [hi.prod_left_ae,(hf.integrable le_top).prod_left_ae] with ω hω ha
  exact jensen hm ha hω hp

lemma const (P : Measure Ω) [IsProbabilityMeasure P] (p : ℕ) (c : ℝ) :
    MomentBound P p (fun _ => c) |c| :=
  ⟨memLp_const _,abs_nonneg _,by simp⟩

end
end SKSharp.MomentBound
