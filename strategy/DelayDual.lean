module
public import DelayAverage

@[expose] public section

open MeasureTheory
namespace SKSharp.Delay
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {F : Ω → ℝ} {Q : ℝ}

omit [IsProbabilityMeasure P] in
lemma pos_bounded (hf : MemLp F ⊤ P) : MemLp (fun ω => max (F ω) 0) ⊤ P := by
  apply hf.mono (hf.aestronglyMeasurable.sup aestronglyMeasurable_const)
  exact .of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)

omit [IsProbabilityMeasure P] in
lemma pairing_pos (P : Measure Ω) (n : ℕ) (F : Ω → ℝ) (b : ℝ) :
    pairing P n F (fun ω => b * max (F ω) 0) =
      b^(n+1) * ∫ ω, max (F ω) 0 ^ (n+2) ∂P := by
  rw [pairing,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rcases le_total (F ω) 0 with h|h
  · simp [max_eq_right h]
  rw [max_eq_left h,mul_pow,pow_succ' _ (n+1)]
  ring

omit [IsProbabilityMeasure P] in
lemma positive (hf : MemLp F ⊤ P) (hq : 0 ≤ Q)
    (hp : ∀ W, Dual P n W → pairing P n F W ≤ Q) :
    (∫ ω, max (F ω) 0 ^ (n+2) ∂P) ≤ Q^(n+2) := by
  let S := ∫ ω, max (F ω) 0 ^ (n+2) ∂P
  have hn : 0 ≤ S := integral_nonneg fun _ => pow_nonneg (le_max_right _ _) _
  rcases hn.eq_or_lt with h|h
  · exact h.ge.trans (pow_nonneg hq _)
  let b := S^(((n+2:ℕ):ℝ)⁻¹)
  have hb : 0 < b := Real.rpow_pos_of_pos h _
  have hbs : b^(n+2) = S := Real.rpow_inv_natCast_pow hn (by omega)
  have hd : Dual P n (fun ω => b⁻¹ * max (F ω) 0) := by
    refine ⟨(pos_bounded hf).const_mul _, .of_forall (fun ω =>
      mul_nonneg (inv_nonneg.mpr hb.le) (le_max_right _ _)),?_⟩
    simp only [mul_pow, integral_const_mul,inv_pow]
    exact (inv_mul_le_iff₀ (pow_pos hb _)).mpr (by rw [mul_one,hbs])
  have he := hp _ hd
  rw [pairing_pos, inv_pow, inv_mul_le_iff₀ (pow_pos hb _)] at he
  change S ≤ _ at he
  rw [← hbs,pow_succ _ (n+1)] at he
  rw [← show b^(n+2) = ∫ ω, max (F ω) 0 ^ (n+2) ∂P from hbs]
  exact pow_le_pow_left₀ hb.le (le_of_mul_le_mul_left he (pow_pos hb _)) _

theorem moment (hf : MemLp F ⊤ P) (hq : 0 ≤ Q)
    (hp : ∀ W, Dual P n W → |pairing P n F W| ≤ Q) :
    (∫ ω, |F ω|^(n+2) ∂P) ≤ 2 * Q^(n+2) := by
  have h₁ := positive hf hq (fun W d => (le_abs_self _).trans (hp W d))
  have h₂ := positive (n := n) hf.neg hq (fun W d => by
    simpa only [pairing,Pi.neg_apply,neg_mul,integral_neg] using
      (neg_le_abs _).trans (hp W d))
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← integral_add ((Power.boundedPow (pos_bounded hf) _).integrable le_top)
    ((Power.boundedPow (pos_bounded hf.neg) _).integrable le_top)]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with ω
  rcases le_total (F ω) 0 with h|h
  · simp [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  simp [abs_of_nonneg h, max_eq_left h,max_eq_right (neg_nonpos.mpr h)]

end
end SKSharp.Delay
