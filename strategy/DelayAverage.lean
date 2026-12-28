module
public import DelayShift

@[expose] public section

open MeasureTheory Set
namespace SKSharp.Delay
noncomputable section

variable {Ω T : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Ω → ℝ} {n : ℕ} {a B δ h L : ℝ} [MeasurableSpace T]
  {χ : Measure T} [IsFiniteMeasure χ] {t : T → ℝ} {F H : T → Ω → ℝ}

def loss (n : ℕ) (a B δ h L : ℝ) :=
  4 * δ + 3 * a * B + ((n:ℝ)+1)^3 * B / a * (L * (2*h))

structure Near (P : Measure Ω) (n : ℕ) (F H : Ω → ℝ) (B δ : ℝ)
    (l m : MeasurableSpace Ω) : Prop where
  bounded : MemLp F ⊤ P
  projection : H =ᵐ[P] P[F|l]
  known : ∃ G, MemLp G ⊤ P ∧ StronglyMeasurable[m] G ∧
    (∫ ω, |G ω|^(n+2) ∂P) ≤ B^(n+2) ∧
    (∫ ω, |F ω-G ω|^(n+2) ∂P) ≤ δ^(n+2)

theorem Marginal.weak (c : Marginal χ t L) (d : Dual P n W)
    (hh : 0 ≤ h) (ha : 0 < a) (hb : 0 < B) (he : 0 < δ)
    {m : ℝ → MeasurableSpace Ω} (hm : Monotone m) (hm₀ : ∀ s, m s ≤ m₀)
    (hs : ∀ᵐ z ∂χ, ∃ l, m (t z-h) ≤ l ∧ l ≤ m (t z+h) ∧
      Near P n (F z) (H z) B δ l (m (t z+h)))
    (hi : Integrable (fun z => pairing P n (F z) W - pairing P n (H z) W) χ) :
    |∫ z, pairing P n (F z) W - pairing P n (H z) W ∂χ| ≤ loss n a B δ h L := by
  let A := fun s => price P (m s) n W
  have hm' : Monotone A := fun _ _ hu => d.price_le (hm hu) (hm₀ _)
  obtain ⟨hj,hstep⟩ := c.shift hm' (fun s => ⟨d.price_nonneg _,d.price_le_one (hm₀ s)⟩) hh
  let C := ((n:ℝ)+1)^3 * B / a
  have hc : 0 ≤ C := by unfold C; positivity
  have hc' : 0 ≤ 4 * δ + 3 * a * B := by positivity
  have hf := integrable_const (μ := χ) (4 * δ + 3 * a * B)
  apply abs_integral_le_integral_abs.trans
  refine (integral_mono_ae hi.abs (hf.add (hj.const_mul C)) ?_).trans ?_
  · filter_upwards [hs] with z hz
    obtain ⟨l, hl, hl', hg, hp, G, hG, hGm, hGB, hge⟩ := hz
    apply (d.delay hl' (hm₀ _) hg hp hG hGm hb hGB he hge ha).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (d.price_le hl (hl'.trans (hm₀ _))) _) hc)
  rw [integral_add' hf (hj.const_mul C),integral_const,smul_eq_mul,integral_const_mul]
  exact add_le_add (mul_le_of_le_one_left hc' c.mass) (mul_le_mul_of_nonneg_left hstep hc)

theorem loss_le (n : ℕ) (ha : 0 < a) (hb : 0 ≤ B) (_hδ : 0 ≤ δ)
    (hl : L * (2*h) ≤ a^2) :
    loss n a B δ h L ≤ 4 * δ + 4 * ((n:ℝ)+1)^3 * a * B := by
  have h₁ : 1 ≤ ((n:ℝ)+1)^3 := one_le_pow₀ (by simp)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg ha.le hb)
  have h₃ := mul_le_mul_of_nonneg_left hl (show 0 ≤ ((n:ℝ)+1)^3 * B / a by positivity)
  have h₄ : ((n:ℝ)+1)^3 * B / a * a^2 = ((n:ℝ)+1)^3 * a * B := by field_simp
  unfold loss
  linarith only [h₂,h₃,h₄]

end
end SKSharp.Delay
