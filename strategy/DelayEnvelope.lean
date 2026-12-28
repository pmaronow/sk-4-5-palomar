module
public import PathCeiling

@[expose] public section

open MeasureTheory Set
namespace SKSharp.Delay
noncomputable section

variable {Ω T : Type*} {l₀ m₀ : MeasurableSpace Ω} [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {χ : Measure T} [IsFiniteMeasure χ]
  {n : ℕ} {W : Ω → ℝ} {F : T → Ω → ℝ} {t : T → ℝ} {h L a B δ C ε : ℝ}

theorem Marginal.envelope (c : Marginal χ t L) (d : Dual P n W)
    (hh : 0 ≤ h) (ha : 0 < a) (hb : 0 < B) (he : 0 < δ)
    {m : ℝ → MeasurableSpace Ω} (hm : Monotone m) (hm₀ : ∀ s, m s ≤ m₀)
    (hf : MemLp (Function.uncurry F) ⊤ (χ.prod P))
    (hs : ∀ᵐ z ∂χ, ∀ l : MeasurableSpace Ω, Near P n (F z) P[F z|l] B δ l (m (t z+h)))
    (hf0 : ∀ᵐ z ∂χ, ∀ ω, 0 ≤ F z ω)
    (hε : 0 < ε) (hc : Ceiling P (n+2) (fun ω => ∫ z, F z ω ∂χ) C ε) :
    ∃ g : T → ℝ, Integrable g χ ∧
      (∫ z, g z ∂χ) ≤ C * (∫ ω, W ω^(n+1) ∂P) + 2*ε + loss n a B δ h L ∧
      ∀ᵐ z ∂χ, 0 ≤ g z ∧ pairing P n (F z) W ≤ g z ∧
        ∀ l : MeasurableSpace Ω, m (t z-h) ≤ l → l ≤ m (t z+h) →
          @pairing _ m₀ P n P[F z|l] W ≤ g z := by
  let A := fun s => price P (m s) n W
  have hm' : Monotone A := fun _ _ hu => d.price_le (hm hu) (hm₀ _)
  have hb' (s) : A s ∈ Icc (0:ℝ) 1 := ⟨d.price_nonneg _,d.price_le_one (hm₀ _)⟩
  obtain ⟨hj,hstep⟩ := c.shift hm' hb' hh
  let K := ((n:ℝ)+1)^3 * B / a
  have hk : 0 ≤ K := by unfold K; positivity
  let R := 4*δ + 3*a*B
  have hr : 0 ≤ R := by unfold R; positivity
  obtain ⟨hi,hi'⟩ := pairing_average d hf
  have hu := integral_const (μ := χ) R
  rw [smul_eq_mul] at hu
  let U := fun z => R + K * step A h (t z)
  have hu' : Integrable U χ := (integrable_const _).add (hj.const_mul K)
  refine ⟨fun z => pairing P n (F z) W + U z,hi.add hu',?_,?_⟩
  · rw [integral_add hi hu',hi']
    refine add_le_add (hc.dual hε (average_bounded hf) d) ?_
    unfold U
    rw [integral_add (integrable_const _) (hj.const_mul _),hu,integral_const_mul]
    exact add_le_add (mul_le_of_le_one_left hr c.mass) (mul_le_mul_of_nonneg_left hstep hk)
  filter_upwards [hs,hf0] with z hz hz'
  have hp : 0 ≤ pairing P n (F z) W := integral_nonneg_of_ae
    (d.positive.mono fun ω hw => mul_nonneg (hz' ω) (pow_nonneg hw _))
  have hU : 0 ≤ U z := add_nonneg hr (mul_nonneg hk (step_bdd hm' hb' hh _).1)
  refine ⟨add_nonneg hp hU,le_add_of_nonneg_right hU,?_⟩
  intro l hl hl'
  let _ : MeasurableSpace Ω := m₀
  obtain ⟨hF,hH,G,hG,hg,hgB,hgδ⟩ := hz l
  have hv := (abs_le.mp (d.delay hl' (hm₀ _) hF hH hG hg hb hgB he hgδ ha)).1
  have hs' := mul_le_mul_of_nonneg_left (sub_le_sub_left (d.price_le hl
    (hl'.trans (hm₀ _))) (price P (m (t z+h)) n W)) hk
  change _ ≤ pairing P n (F z) W + (R+K*(price P (m (t z+h)) n W - price P (m (t z-h)) n W))
  unfold K R at *
  linarith only [hv,hs']

theorem fixed_envelope (d : Dual P n W) (hl : l₀ ≤ m₀)
    (hf : MemLp (Function.uncurry F) ⊤ (χ.prod P))
    (hε : 0 < ε) (hc : Ceiling P (n+2) (fun ω => ∫ z, F z ω ∂χ) C ε) :
    ∃ g : T → ℝ, Integrable g χ ∧
      (∫ z, g z ∂χ) ≤ C * (∫ ω, W ω^(n+1) ∂P) + 2*ε ∧
      ∀ z, MemLp (F z) ⊤ P → pairing P n P[F z|l₀] W = g z := by
  have d' := d.atLevel hl
  obtain ⟨hi,hi'⟩ := pairing_average d' hf
  refine ⟨_,hi,?_,fun z hz => d.project hl (.refl _ _) hz⟩
  have he : (∫ ω, root P l₀ n W ω^(n+1) ∂P) = ∫ ω, W ω^(n+1) ∂P :=
    (integral_congr_ae ((d.conditional l₀).mono fun _ h => h.2)).trans (integral_condExp hl)
  rw [hi',← he]
  exact hc.dual hε (average_bounded hf) d'

end
end SKSharp.Delay
