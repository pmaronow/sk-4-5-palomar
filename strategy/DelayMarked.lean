module
public import DelayEnvelope
public import DelayNormalize

@[expose] public section

open MeasureTheory Set
namespace SKSharp.Delay
noncomputable section

variable {Ω T : Type*} {l₀ m₀ : MeasurableSpace Ω} [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {χ : Measure T} [IsFiniteMeasure χ]
  {n : ℕ} {Z : Ω → ℝ} {F : T → Ω → ℝ} {t : T → ℝ} {u M h L a B δ C ε : ℝ}

def bill (n : ℕ) (u M C E D : ℝ) :=
  (2*C + E/u)*D + E * u^(n+1) * M

def markTest (P : Measure Ω) (Z F : Ω → ℝ) := ∫ ω, F ω * Z ω ∂P

structure Covers (P : Measure Ω) (Z F : Ω → ℝ)
    (low high fixed : MeasurableSpace Ω) (g : ℝ) : Prop where
  nonneg : 0 ≤ g
  raw : @markTest _ m₀ P Z F ≤ g
  still : @markTest _ m₀ P Z P[F|fixed] ≤ g
  moving : ∀ l : MeasurableSpace Ω, low ≤ l → l ≤ high → @markTest _ m₀ P Z P[F|l] ≤ g

theorem Marginal.charge (c : Marginal χ t L) (d : Mark P Z M) (hu : 0 < u)
    (hh : 0 ≤ h) (ha : 0 < a) (hb : 0 < B) (he : 0 < δ)
    {m : ℝ → MeasurableSpace Ω} (hm : Monotone m) (hm₀ : ∀ s, m s ≤ m₀) (hl : l₀ ≤ m₀)
    (hf : MemLp (Function.uncurry F) ⊤ (χ.prod P))
    (hs : ∀ᵐ z ∂χ, ∀ l : MeasurableSpace Ω, Near P n (F z) P[F z|l] B δ l (m (t z+h)))
    (hf0 : ∀ᵐ z ∂χ, ∀ ω, 0 ≤ F z ω)
    (hε : 0 < ε) (hc : Ceiling P (n+2) (fun ω => ∫ z, F z ω ∂χ) C ε) :
    ∃ g : T → ℝ, Integrable g χ ∧
      (∫ z, g z ∂χ) ≤ bill n u M C (4*ε + loss n a B δ h L) (∫ ω, Z ω ∂P) ∧
      ∀ᵐ z ∂χ, Covers P Z (F z) (m (t z-h)) (m (t z+h)) l₀ (g z) := by
  obtain ⟨W,dw,hw⟩ := d.normalize hu n
  let R := factor P n u M Z
  have hr : 0 < R := d.positive hu n
  have heq (G) : markTest P Z G = R * pairing P n G W := mark_pair hw G
  obtain ⟨g,hg,hg',hge⟩ := c.envelope dw hh ha hb he hm hm₀ hf hs hf0 hε hc
  obtain ⟨g',hi,hi',hie⟩ := fixed_envelope dw hl hf hε hc
  refine ⟨fun z => R * (g z + g' z),(hg.add hi).const_mul R,?_,?_⟩
  · rw [integral_const_mul,integral_add hg hi]
    refine (mul_le_mul_of_nonneg_left (add_le_add hg' hi') hr.le).trans_eq ?_
    have hmass : (∫ ω, Z ω ∂P) = R * ∫ ω, W ω^(n+1) ∂P := mark_mass hw
    rw [bill]
    let e := 4*ε + loss n a B δ h L
    calc
      _ = 2*C*(R*(∫ ω, W ω^(n+1) ∂P)) + e * R := by unfold e; ring
      _ = _ := by rw [← hmass]; unfold R factor e; ring
  filter_upwards [hge,hs,hf0] with z hz hs' h0
  have hfix : pairing P n P[F z|l₀] W = g' z := hie z (hs' l₀).bounded
  have hgp : 0 ≤ g' z := by
    rw [← hfix]
    have hu' : 0 ≤ᵐ[P] P[F z|l₀] := condExp_nonneg (.of_forall h0)
    exact integral_nonneg_of_ae
      ((hu'.and dw.positive).mono fun _ hω => mul_nonneg hω.1 (pow_nonneg hω.2 _))
  refine ⟨mul_nonneg hr.le (add_nonneg hz.1 hgp),?_,?_,?_⟩
  · rw [heq]
    exact mul_le_mul_of_nonneg_left (hz.2.1.trans (le_add_of_nonneg_right hgp)) hr.le
  · rw [heq,hfix]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hz.1) hr.le
  intro l lo high
  rw [heq]
  exact mul_le_mul_of_nonneg_left ((hz.2.2 l lo high).trans (le_add_of_nonneg_right hgp)) hr.le

end
end SKSharp.Delay
