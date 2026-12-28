module
public import MovingRectanglePrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Moving
noncomputable section

open SKSharp.Path

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {D : Trial}

variable (hN : 2 ≤ D.N) (ht : 0 < D.ρ)

variable {T : Type*} [MeasurableSpace T] {ν : Measure Level} [IsFiniteMeasure ν]
  {χ : Measure T} [IsFiniteMeasure χ] {H : T → Point D → ℝ}
  {p p' l r c d : T → Level} {C E R ε B : ℝ} {L : StieltjesFunction Level}

def bothLater (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (ν : Measure Level)
    (p p' l r c d : Level) (A : Level → Level → ℝ) (W : Point D → ℝ) :=
  mixedIntegral (law D) (ν.restrict (Ioc l r)) (ν.restrict (Ioc c d)) A W
    (forecastDiff hN ht p p') (forecastDiff hN ht p p')

theorem bothLater_price (hν : ν ≤ freeMeasure D) (h : Weight (law D) χ H C E)
    (hχ : χ.real univ ≤ 1) (hL : L.measure.real univ ≤ 1) (hLc : Continuous L)
    (hR : 1 ≤ R) (hε : 0 < ε) (hl : Endpoint χ l R) (hr : Endpoint χ r R)
    (hc : Endpoint χ c R) (hd : Endpoint χ d R)
    (hk : ∀ᵐ z ∂χ, p z ≤ p' z ∧ StronglyMeasurable[past D (p z)] (H z))
    (hB : 0≤B) {V : T → ℝ}
    (hv : ∀ᵐ z ∂χ, V z = 0 ∨ (l z ≤ r z ∧ c z ≤ d z ∧
      ∃ (A : Level → Level → ℝ) (W : Point D → ℝ) (M : ℝ),
        Rectangle L L B A ∧ Measurable W ∧ (∀ ω, |W ω| ≤ M) ∧
        (∀ᵐ ω ∂law D, |W ω| ≤ H z ω) ∧
        V z = bothLater hN ht ν (p z) (p' z) (l z) (r z) (c z) (d z) A W)) :
    Majorant χ (fun z => |V z|) (192 * B * payment C E R (∫ q, scoreRate D q ∂ν) ε) := by
  have h₁ := forecastDiff_cost hN ht hν h hχ hL hR hε hl hr hk
  have h₂ := forecastDiff_cost hN ht hν h hχ hL hR hε hc hd hk
  have hp := ((h₁.pair h₂ (by norm_num : (0:ℝ)<1)).scale hB)
  refine (hp.enlarge (le_of_eq (by ring))).mono ?_
  filter_upwards [hv,h₁.bounded,h₂.bounded] with z hz h₁z h₂z
  rcases hz with hz | ⟨hlr,hcd,A,W,M,hA,hW,hw,hh,hz⟩
  · rw [hz,abs_zero]
    exact mul_nonneg hB (integral_nonneg_of_ae (h₁z.2.1.mono fun _ ha =>
      mul_nonneg ha (mul_nonneg (abs_nonneg _) (abs_nonneg _))))
  rw [hz]
  exact mixedIntegral_price hA hLc (forecastDiff_meas hN ht _ _) (forecastDiff_meas hN ht _ _)
    (forecastDiff_bound hN ht _ _) (forecastDiff_bound hN ht _ _) hW hw hh hlr hcd
    ((h₁z.1.fun_mul (h₁z.2.2.abs.fun_mul (r:=⊤) h₂z.2.2.abs)).integrable le_top)

end
end SKSharp.Moving
