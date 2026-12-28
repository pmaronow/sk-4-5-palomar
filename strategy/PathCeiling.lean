module
public import PathAverage

@[expose] public section

open MeasureTheory Set
namespace SKSharp
noncomputable section

def Ceiling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℕ) (F : Ω → ℝ)
    (B δ : ℝ) : Prop :=
  ∃ E, MomentBound P p E δ ∧ ∀ᵐ ω ∂P, F ω ≤ B + E ω

namespace Ceiling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p n : ℕ} {F G W : Ω → ℝ} {B C δ ε : ℝ}

omit [IsProbabilityMeasure P] in
lemma weaken (h : Ceiling P p F B δ) (hb : B ≤ C) (he : δ ≤ ε) : Ceiling P p F C ε := by
  obtain ⟨E,hm,hf⟩ := h
  exact ⟨E,hm.enlarge he,hf.mono fun _ hw => hw.trans (add_le_add hb le_rfl)⟩

omit [IsProbabilityMeasure P] in
lemma mono (h : Ceiling P p F B δ) (he : G ≤ᵐ[P] F) : Ceiling P p G B δ := by
  obtain ⟨E,hm,hf⟩ := h
  exact ⟨E,hm,he.trans hf⟩

omit [IsProbabilityMeasure P] in
lemma from_center (he : MomentBound P p (fun ω => F ω-C) δ)
    (h : C ≤ B) : Ceiling P p F B δ :=
  ⟨_,he,.of_forall fun ω => by linarith only [h]⟩

omit [IsProbabilityMeasure P] in
lemma from_zero (he : MomentBound P p F δ) : Ceiling P p F 0 δ :=
  ⟨F,he,.of_forall fun ω => by simp⟩

lemma add (hf : Ceiling P p F B δ) (hg : Ceiling P p G C ε) (hp : 0 < p) :
    Ceiling P p (fun ω => F ω + G ω) (B+C) (δ+ε) := by
  obtain ⟨E,hm,hf⟩ := hf
  obtain ⟨V,hv,hg⟩ := hg
  refine ⟨E+V,hm.add hv hp,?_⟩
  filter_upwards [hf,hg] with ω hω hω'
  rw [Pi.add_apply]
  linarith only [hω,hω']

omit [IsProbabilityMeasure P] in
lemma scale (hf : Ceiling P p F B δ) {c : ℝ} (hc : 0 ≤ c) :
    Ceiling P p (fun ω => c * F ω) (c*B) (c*δ) := by
  obtain ⟨E,hm,hf⟩ := hf
  have hv := hm.scale c
  rw [abs_of_nonneg hc] at hv
  refine ⟨_,hv,?_⟩
  filter_upwards [hf] with ω hω
  simpa only [mul_add] using mul_le_mul_of_nonneg_left hω hc

lemma perturb (hf : Ceiling P p F B δ) (he : MomentBound P p (F-G) ε) (hp : 0 < p) :
    Ceiling P p G B (δ+ε) := by
  obtain ⟨E,hm,hf⟩ := hf
  refine ⟨_,hm.sub he hp,?_⟩
  filter_upwards [hf] with ω hω
  simp only [Pi.sub_apply]
  linarith only [hω]

lemma dual (h : Ceiling P (n+2) F B δ) (hd : 0 < δ) (hf : MemLp F ⊤ P) (d : Delay.Dual P n W) :
    Delay.pairing P n F W ≤ B * (∫ ω, W ω^(n+1) ∂P) + 2*δ := by
  obtain ⟨E,hm,he⟩ := h
  have hw := Power.boundedPow d.bounded (n+1)
  have hu := (Delay.bounded_mul hm.bounded hw).integrable le_top
  refine le_trans ?_ (add_le_add le_rfl ((le_abs_self _).trans (d.pair hm.bounded hd hm.bound)))
  rw [← integral_const_mul,← integral_add ((hw.integrable le_top).const_mul _) hu]
  refine integral_mono_ae ((Delay.bounded_mul hf hw).integrable le_top)
    (((hw.integrable le_top).const_mul _).add hu) ?_
  filter_upwards [he,d.positive] with ω hω hw'
  simpa only [add_mul] using mul_le_mul_of_nonneg_right hω (pow_nonneg hw' (n+1))

end Ceiling
end
end SKSharp
