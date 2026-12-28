module
public import DelayResult

@[expose] public section

open MeasureTheory
namespace SKSharp
noncomputable section

structure MomentBound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ℕ) (F : Ω → ℝ) (B : ℝ) : Prop where
  bounded : MemLp F ⊤ P
  nonneg : 0 ≤ B
  bound : (∫ ω, |F ω|^p ∂P) ≤ B^p

namespace MomentBound

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F G : Ω → ℝ} {p q j : ℕ} {B C : ℝ}

omit [IsProbabilityMeasure P] in
lemma iff_norm (hp : 0 < p) (hf : MemLp F ⊤ P) (hb : 0 ≤ B) :
    MomentBound P p F B ↔ lpNorm F p P ≤ B := by
  have hn : (p : ENNReal) ≠ 0 := by exact_mod_cast hp.ne'
  rw [lpNorm_eq_integral_norm_rpow_toReal hn (by simp) hf.aestronglyMeasurable,
    ENNReal.toReal_natCast,Real.rpow_inv_le_iff_of_pos (by positivity) hb (by positivity)]
  simp only [Real.norm_eq_abs,Real.rpow_natCast]
  exact ⟨fun h => h.bound,fun h => ⟨hf,hb,h⟩⟩

omit [IsProbabilityMeasure P] in
lemma norm (hf : MomentBound P p F B) (hp : 0 < p) :
    lpNorm F p P ≤ B := (iff_norm hp hf.bounded hf.nonneg).mp hf

omit [IsProbabilityMeasure P] in
lemma enlarge (hf : MomentBound P p F B) (h : B ≤ C) : MomentBound P p F C :=
  ⟨hf.bounded,hf.nonneg.trans h,hf.bound.trans (pow_le_pow_left₀ hf.nonneg h _)⟩

lemma power (hf : MomentBound P (j*p) F B) :
    MomentBound P p (fun ω => F ω^j) (B^j) := by
  refine ⟨Power.boundedPow hf.bounded _,pow_nonneg hf.nonneg _,?_⟩
  simpa only [abs_pow,← pow_mul] using hf.bound

omit [IsProbabilityMeasure P] in
lemma abs (hf : MomentBound P p F B) : MomentBound P p (fun ω => |F ω|) B :=
  ⟨hf.bounded.abs,hf.nonneg,by simpa only [abs_abs] using hf.bound⟩

lemma lower (hf : MomentBound P q F B) (h : p ≤ q) : MomentBound P p F B := by
  rcases p.eq_zero_or_pos with hp|hp
  · subst p
    exact ⟨hf.bounded,hf.nonneg,by simp⟩
  refine (iff_norm hp hf.bounded hf.nonneg).mpr (le_trans ?_ (hf.norm (hp.trans_le h)))
  exact ENNReal.toReal_mono
    (hf.bounded.mono_exponent (show (q:ENNReal) ≤ ⊤ from le_top)).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (Nat.cast_le.mpr h))

lemma add (hf : MomentBound P p F B) (hg : MomentBound P p G C) (hp : 0 < p) :
    MomentBound P p (F+G) (B+C) := by
  have hn : 1 ≤ (p:ENNReal) := by exact_mod_cast hp
  exact (iff_norm hp (hf.bounded.add hg.bounded) (add_nonneg hf.nonneg hg.nonneg)).mpr
    ((lpNorm_add_le (hf.bounded.mono_exponent le_top) hn).trans
      (add_le_add (hf.norm hp) (hg.norm hp)))

lemma sub (hf : MomentBound P p F B) (hg : MomentBound P p G C) (hp : 0 < p) :
    MomentBound P p (F-G) (B+C) := by
  have hn : 1 ≤ (p:ENNReal) := by exact_mod_cast hp
  exact (iff_norm hp (hf.bounded.sub hg.bounded) (add_nonneg hf.nonneg hg.nonneg)).mpr
    ((lpNorm_sub_le (hf.bounded.mono_exponent le_top) hn).trans
      (add_le_add (hf.norm hp) (hg.norm hp)))

lemma cond (hf : MomentBound P p F B) (hp : 0 < p) :
    MomentBound P p P[F|m] B := by
  have hn : 1 ≤ (p:ENNReal) := by exact_mod_cast hp
  exact (iff_norm hp (hf.bounded.condExp le_top) hf.nonneg).mpr
    ((MemLp.lpNorm_condExp_le_lpNorm hn (hf.bounded.mono_exponent le_top)).trans (hf.norm hp))

omit [IsProbabilityMeasure P] in
lemma scale (hf : MomentBound P p F B) (c : ℝ) :
    MomentBound P p (fun ω => c * F ω) (|c| * B) := by
  refine ⟨hf.bounded.const_mul c,mul_nonneg (abs_nonneg _) hf.nonneg,?_⟩
  simp_rw [abs_mul,mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.bound (by positivity)

lemma mono (hf : MomentBound P p F B) (hg : AEStronglyMeasurable G P)
    (h : ∀ᵐ ω ∂P, |G ω| ≤ |F ω|) : MomentBound P p G B := by
  have hg' := hf.bounded.mono hg (by simpa only [Real.norm_eq_abs] using h)
  refine ⟨hg',hf.nonneg,le_trans ?_ hf.bound⟩
  exact integral_mono_ae ((Power.boundedPow hg'.abs p).integrable le_top)
    ((Power.boundedPow hf.bounded.abs p).integrable le_top)
    (h.mono fun _ h' => pow_le_pow_left₀ (abs_nonneg _) h' _)

lemma mul (hf : MomentBound P (2*p) F B) (hg : MomentBound P (2*p) G C) :
    MomentBound P p (fun ω => F ω * G ω) (B*C) := by
  refine ⟨Delay.bounded_mul hf.bounded hg.bounded,mul_nonneg hf.nonneg hg.nonneg,?_⟩
  apply (sq_le_sq₀ (integral_nonneg fun _ => by positivity)
    (pow_nonneg (mul_nonneg hf.nonneg hg.nonneg) _)).mp
  simp_rw [abs_mul,mul_pow]
  refine (Power.sqMean ((Power.boundedPow hf.bounded.abs p).mono_exponent le_top)
    ((Power.boundedPow hg.bounded.abs p).mono_exponent le_top)).trans ?_
  simp only [Pi.abs_apply,← pow_mul,mul_comm p 2]
  exact mul_le_mul hf.bound hg.bound (integral_nonneg fun _ => by positivity)
    (pow_nonneg hf.nonneg _)

end MomentBound
end
end SKSharp
