module
public import Mathlib

@[expose] public section

open MeasureTheory Real
namespace SKSharp.Reciprocal
noncomputable section

def gap (d A B C : ℝ) := B - A + d * (C - A)

structure Compatible (d a b c : ℝ) : Prop where
  pos : 0 < d
  aPos : 0 < a
  bPos : 0 < b
  bUnit : b ≤ 1
  cPos : 0 < c
  mass : 1/b + d/c ≤ (1+d)/a

variable {d a b c k : ℝ}

theorem of_square {K θ A : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1)
    (hc : 0 < c) (ht : 0 < θ) (ht1 : θ ≤ 1/4)
    (hA : A = 2*a - b + K*(a-b)^2) (hC : c = (1-θ)*a + θ*A)
    (hnear : a ≠ b → 2 ≤ K*b ∧ K*(a-b) ≤ 1) :
    Compatible (1/θ) a b c := by
  refine ⟨by positivity, ha, hb, hb1, hc, ?_⟩
  have hr : 0 ≤ (a-b)^2 * (K*b-1-θ*(1+K*(a-b))) := by
    by_cases he : a = b
    · simp [he]
    obtain ⟨hl,hu⟩ := hnear he
    apply mul_nonneg (sq_nonneg _)
    linarith only [hl,ht1,mul_le_mul_of_nonneg_left hu ht.le]
  have h : 0 ≤ ((1+1/θ)/a - (1/b+(1/θ)/c)) * (a*b*c) := by
    have he : ((1+1/θ)/a - (1/b+(1/θ)/c)) * (a*b*c) =
        (a-b)^2 * (K*b-1-θ*(1+K*(a-b))) := by
      field_simp
      rw [hC,hA]
      ring
    exact he.symm ▸ hr
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (by positivity))

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  exact (mul_le_mul_of_nonneg_left h hx.le).trans_eq (by field_simp)

private theorem bound {f g G p q w u v r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hw : 0 < w) (hg : 0 < g) (hG : 0 < G)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hf : f ≤ log g - log G + (1+u)*(log q-log p) + v*(log w-log p) - r*log p) :
    p*f ≤ q*g/G - p + u*(q-p) + v*(w-p) + r*(1-p) := by
  have h₀ := tangent hp (div_pos (mul_pos hq hg) hG)
  rw [log_div (mul_pos hq hg).ne' hG.ne', log_mul hq.ne' hg.ne'] at h₀
  have h₁ := mul_le_mul_of_nonneg_left (tangent hp hq) hu
  have h₂ := mul_le_mul_of_nonneg_left (tangent hp hw) hv
  have h₃ := mul_le_mul_of_nonneg_left (tangent hp zero_lt_one) hr
  rw [log_one] at h₃
  linarith only [mul_le_mul_of_nonneg_left hf hp.le, h₀, h₁, h₂, h₃]

def density (a A₀ A : ℝ) := exp (a * (A - A₀))

theorem pointwise (h : Compatible d a b c) (hk : 1 ≤ k)
    {A B C A₀ B₀ C₀ f g G : ℝ} (hg : 0 < g) (hG : 0 < G)
    (hf : f ≤ log g + k*gap d A B C) :
    let p := density a A₀ A
    let q := density b B₀ B
    let w := density c C₀ C
    p * (f - log G - k*gap d A₀ B₀ C₀) ≤
      q*g/G - p + (k/b-1)*(q-p) + (k*d/c)*(w-p) +
        (k*((1+d)/a - (1/b+d/c)))*(1-p) := by
  have ha := h.aPos
  have hb := h.bPos
  have hc := h.cPos
  have hd := h.pos
  have hk0 := zero_lt_one.trans_le hk
  have hu := sub_nonneg.mpr ((one_le_div hb).mpr (h.bUnit.trans hk))
  refine bound (exp_pos _) (exp_pos _) (exp_pos _) hg hG hu (by positivity)
    (mul_nonneg hk0.le (sub_nonneg.mpr h.mass)) ?_
  simp only [density, log_exp]
  refine (sub_le_sub (sub_le_sub hf (le_refl (log G))) (le_refl (k*gap d A₀ B₀ C₀))).trans ?_
  exact le_of_eq (by unfold gap; field_simp; ring)

private theorem average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p q w F G : Ω → ℝ} {D u v r : ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ) (hw : Integrable w μ)
    (mp : ∫ x, p x ∂μ = 1) (mq : ∫ x, q x ∂μ = 1) (mw : ∫ x, w x ∂μ = 1)
    (hf : Integrable F μ) (hg : Integrable G μ)
    (h : ∀ x, F x - p x * D ≤ G x - p x + u * (q x-p x) +
      v * (w x-p x) + r * (1-p x)) :
    ∫ x, F x ∂μ ≤ D + (∫ x, G x ∂μ) - 1 := by
  have h₁ := (hg.sub hp).add ((hq.sub hp).const_mul u)
  have h₂ := h₁.add ((hw.sub hp).const_mul v)
  have h₃ := (integrable_const (1:ℝ)).sub hp
  have h₄ := integral_mono (hf.sub (hp.mul_const D)) (h₂.add (h₃.const_mul r)) h
  rw [integral_sub' hf (hp.mul_const D), integral_mul_const,
      integral_add' h₂ (h₃.const_mul r), integral_add' h₁ ((hw.sub hp).const_mul v),
      integral_add' (hg.sub hp) ((hq.sub hp).const_mul u), integral_sub' hg hp,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub' hq hp, integral_sub' hw hp, integral_sub' (integrable_const _) hp,
      integral_const, probReal_univ, one_smul, mp, mq, mw] at h₄
  linarith

theorem step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : Compatible d a b c) (hk : 1 ≤ k)
    {A B C f g : Ω → ℝ} {A₀ B₀ C₀ G : ℝ}
    (hp : Integrable (fun x => density a A₀ (A x)) μ)
    (hq : Integrable (fun x => density b B₀ (B x)) μ)
    (hw : Integrable (fun x => density c C₀ (C x)) μ)
    (mp : ∫ x, density a A₀ (A x) ∂μ = 1)
    (mq : ∫ x, density b B₀ (B x) ∂μ = 1)
    (mw : ∫ x, density c C₀ (C x) ∂μ = 1)
    (hf : Integrable (fun x => density a A₀ (A x) * f x) μ)
    (hg : Integrable (fun x => density b B₀ (B x) * g x) μ)
    (hg0 : ∀ x, 0 < g x) (hG : 0 < G) (havg : ∫ x, density b B₀ (B x) * g x ∂μ = G)
    (hfg : ∀ x, f x ≤ log (g x) + k*gap d (A x) (B x) (C x)) :
    ∫ x, density a A₀ (A x) * f x ∂μ ≤ log G + k*gap d A₀ B₀ C₀ := by
  have hv := average (D := log G + k*gap d A₀ B₀ C₀)
    (u := k/b-1) (v := k*d/c) (r := k*((1+d)/a - (1/b+d/c)))
    hp hq hw mp mq mw hf (hg.div_const G) (fun x => by
      rw [← mul_sub, ← sub_sub]
      exact pointwise h hk (hg0 x) hG (hfg x))
  rw [integral_div, havg, div_self hG.ne', add_sub_cancel_right] at hv
  exact hv

end
end SKSharp.Reciprocal
