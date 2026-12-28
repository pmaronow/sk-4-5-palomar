module
public import DelayDual

@[expose] public section

open MeasureTheory Set
namespace SKSharp.Delay
noncomputable section

variable {Ω T : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Ω → ℝ} {n : ℕ} {a B δ h L : ℝ} [MeasurableSpace T]
  {χ : Measure T} [IsFiniteMeasure χ] {t : T → ℝ} {F H : T → Ω → ℝ}

lemma average_bounded (hf : MemLp (Function.uncurry F) ⊤ (χ.prod P)) :
    MemLp (fun ω => ∫ z, F z ω ∂χ) ⊤ P := by
  have ht := hf.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at ht
  obtain ⟨K,hK⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ht
  refine MemLp.of_bound (hf.integrable le_top).integral_prod_right.aestronglyMeasurable
    (χ.real univ * (K:ℝ)) ?_
  have he : ∀ᵐ z ∂χ.prod P, ‖F z.1 z.2‖₊ ≤ K := hK
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)] with ω hw
  have he' : ∀ᵐ z ∂χ, ‖F z ω‖ ≤ (K:ℝ) := hw
  simpa only [integral_const,smul_eq_mul] using
    norm_integral_le_of_norm_le (integrable_const (μ := χ) (K:ℝ)) he'

lemma pairing_average (d : Dual P n W) (hf : MemLp (Function.uncurry F) ⊤ (χ.prod P)) :
    Integrable (fun z => pairing P n (F z) W) χ ∧
    (∫ z, pairing P n (F z) W ∂χ) = pairing P n (fun ω => ∫ z, F z ω ∂χ) W := by
  have hi : Integrable (Function.uncurry fun z ω => F z ω * W ω^(n+1)) (χ.prod P) :=
    (bounded_mul hf ((Power.boundedPow d.bounded _).comp_snd χ)).integrable le_top
  refine ⟨hi.integral_prod_left,?_⟩
  unfold pairing
  rw [integral_integral_swap hi]
  simp_rw [integral_mul_const]

theorem Marginal.average (c : Marginal χ t L) (hh : 0 ≤ h)
    (ha : 0 < a) (hb : 0 < B) (he : 0 < δ)
    {m : ℝ → MeasurableSpace Ω} (hm : Monotone m) (hm₀ : ∀ s, m s ≤ m₀)
    (hf : MemLp (Function.uncurry F) ⊤ (χ.prod P))
    (hg : MemLp (Function.uncurry H) ⊤ (χ.prod P))
    (hs : ∀ᵐ z ∂χ, ∃ l, m (t z-h) ≤ l ∧ l ≤ m (t z+h) ∧
      Near P n (F z) (H z) B δ l (m (t z+h))) :
    (∫ ω, |(∫ z, F z ω ∂χ) - ∫ z, H z ω ∂χ|^(n+2) ∂P) ≤
      2 * loss n a B δ h L ^ (n+2) := by
  have hf' := average_bounded hf
  have hg' := average_bounded hg
  apply moment (hf'.sub hg') (by have := c.bound; unfold loss; positivity)
  intro W d
  obtain ⟨hi,hi'⟩ := pairing_average d hf
  obtain ⟨hj,hj'⟩ := pairing_average d hg
  rw [← pairing_sub _ hf' hg' d.bounded,← hi',← hj',← integral_sub hi hj]
  exact c.weak d hh ha hb he hm hm₀ hs (hi.sub hj)

end
end SKSharp.Delay
