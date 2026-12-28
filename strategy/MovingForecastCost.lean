module
public import MovingForecastTotal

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
  {p p' l r : T → Level} {C E R ε B : ℝ} {L : StieltjesFunction Level}

omit [IsFiniteMeasure χ] in
theorem NormCost.add {F G : T → Point D → ℝ} {A : ℝ} (h : NormCost (law D) χ H F A)
    (h' : NormCost (law D) χ H G B) :
    NormCost (law D) χ H (fun z ω => F z ω + G z ω) (2*A+2*B) := by
  have h₁ := h.sub (h'.scale (-1))
  simpa only [neg_one_mul,sub_neg_eq_add,even_two.neg_pow,one_pow,one_mul] using h₁

theorem forecastDiff_cost (hν : ν ≤ freeMeasure D) (h : Weight (law D) χ H C E)
    (hχ : χ.real univ ≤ 1) (hL : L.measure.real univ ≤ 1) (hR : 1 ≤ R)
    (hε : 0 < ε) (hl : Endpoint χ l R) (hr : Endpoint χ r R)
    (hk : ∀ᵐ z ∂χ, p z ≤ p' z ∧ StronglyMeasurable[past D (p z)] (H z)) :
    NormCost (law D) χ H
      (fun z => total ν L (forecastDiff hN ht (p z) (p' z)) (l z) (r z))
      (96 * payment C E R (∫ q, scoreRate D q ∂ν) ε) := by
  have he := (score_control hN ht hν).envelope_cost h hχ hL hR hε hl hr
  have h₁ := he.project (fun z => past D (p z)) (hk.mono fun _ h' => ⟨pastLe hN ht _,h'.2⟩)
  have h₂ := he.project (fun z => past D (p' z))
    (hk.mono fun _ h' => ⟨pastLe hN ht _,h'.2.mono (pastMono D h'.1)⟩)
  apply ((h₂.add h₁).enlarge (le_of_eq (by ring :
    2 * (24 * payment C E R (∫ q, scoreRate D q ∂ν) ε) +
    2 * (24 * payment C E R (∫ q, scoreRate D q ∂ν) ε) =
    96 * payment C E R (∫ q, scoreRate D q ∂ν) ε))).mono
  filter_upwards with z
  refine ⟨(envelope_meas (forecastDiff_meas hN ht _ _) _ _).aestronglyMeasurable,?_⟩
  filter_upwards [forecastDiff_total hN ht hν hL (p z) (p' z) (l z) (r z)] with ω hω
  exact (abs_of_nonneg (envelope_nonneg _ _ _ _ _)).trans_le (hω.trans (le_abs_self _))

end
end SKSharp.Moving
