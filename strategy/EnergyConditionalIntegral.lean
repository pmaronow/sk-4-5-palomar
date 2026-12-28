module
public import EnergyConditional
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Set Filter MeasureTheory
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 625000
set_option backward.isDefEq.respectTransparency false

theorem integral_le_condExp_of_pointwise {Ω T : Type*} {m m₀ : MeasurableSpace Ω} [mT : MeasurableSpace T]
    {P : Measure[m₀] Ω} {ν : Measure T} [IsFiniteMeasure P] [IsFiniteMeasure ν] (hm : m ≤ m₀)
    (F G : T × Ω → ℝ) (hF : @Measurable (T × Ω) ℝ (mT.prod m) _ F)
    (hG : @Measurable (T × Ω) ℝ (mT.prod m₀) _ G) (B : ℝ)
    (hBF : ∀ z, ‖F z‖ ≤ B) (hBG : ∀ z, ‖G z‖ ≤ B)
    (h : ∀ᵐ t ∂ν, (fun ω => F (t,ω)) ≤ᵐ[P] P[(fun ω => G (t,ω))|m]) :
    (fun ω => ∫ t,F (t,ω) ∂ν) ≤ᵐ[P] P[(fun ω => ∫ t,G (t,ω) ∂ν)|m] := by
  have hF₀ : @Measurable (T × Ω) ℝ (mT.prod m₀) _ F := hF.mono
    (sup_le_sup le_rfl (MeasurableSpace.comap_mono hm)) le_rfl
  have hFint (E : Set Ω) : Integrable F (ν.prod (P.restrict E)) :=
    Integrable.of_bound hF₀.aestronglyMeasurable B (.of_forall hBF)
  have hGint (E : Set Ω) : Integrable G (ν.prod (P.restrict E)) :=
    Integrable.of_bound hG.aestronglyMeasurable B (.of_forall hBG)
  have hFfull : Integrable F (ν.prod P) := Integrable.of_bound hF₀.aestronglyMeasurable B (.of_forall hBF)
  have hGfull : Integrable G (ν.prod P) := Integrable.of_bound hG.aestronglyMeasurable B (.of_forall hBG)
  have hFmeas : StronglyMeasurable[m] (fun ω => ∫ t,F (t,ω) ∂ν) := by
    let _ : MeasurableSpace Ω := m
    exact hF.stronglyMeasurable.integral_prod_left'
  refine le_condExp_of_tested hm hFmeas hFfull.integral_prod_right hGfull.integral_prod_right ?_
  intro E hE
  rw [← integral_integral_swap (f := fun t ω => F (t,ω)) (hFint E),
    ← integral_integral_swap (f := fun t ω => G (t,ω)) (hGint E)]
  apply integral_mono_ae (hFint E).integral_prod_left (hGint E).integral_prod_left
  filter_upwards [h] with t ht
  have hFt : Integrable (fun ω => F (t,ω)) P :=
    Integrable.of_bound (hF₀.comp measurable_prodMk_left).aestronglyMeasurable B (.of_forall fun ω => hBF (t,ω))
  have hGt : Integrable (fun ω => G (t,ω)) P :=
    Integrable.of_bound (hG.comp measurable_prodMk_left).aestronglyMeasurable B (.of_forall fun ω => hBG (t,ω))
  rw [← setIntegral_condExp hm hGt hE]
  exact integral_mono_ae hFt.integrableOn integrable_condExp.integrableOn (ae_restrict_of_ae ht)

end
end SKSharp.Energy
