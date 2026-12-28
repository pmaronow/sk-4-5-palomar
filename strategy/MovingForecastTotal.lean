module
public import MovingForecastDiff
public import MovingEnvelopeAverage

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

variable {L : StieltjesFunction Level} {ν : Measure Level} [IsFiniteMeasure ν]

theorem envelope_sub {f g : Level → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (l r : Level) :
    envelope L ν (fun z => f z - g z) l r ≤ envelope L ν f l r + envelope L ν g l r := by
  have hs (s : Set Level) : |∫ z in s, f z-g z ∂ν| ≤
      |∫ z in s, f z ∂ν| + |∫ z in s, g z ∂ν| := by
    rw [integral_sub hf.integrableOn hg.integrableOn]
    exact abs_sub ..
  have hv : variationIntegral L ν (fun z => f z-g z) ≤
      variationIntegral L ν f + variationIntegral L ν g := by
    have h₁ := (leftValue_int hf L.measure).abs
    have h₂ := (leftValue_int hg L.measure).abs
    unfold variationIntegral
    rw [← integral_add' h₁ h₂]
    exact integral_mono (leftValue_int (hf.sub hg) _).abs (h₁.add h₂) (fun z => hs (Iio z))
  unfold envelope
  linarith only [hs (Iic l),hs (Iic r),hv]

theorem forecast_int (p : Level) (ω : Point D) : Integrable (fun z => forecast hN ht p z ω) ν :=
  Integrable.of_bound ((forecast_meas hN ht p).comp
    (measurable_prodMk_right (y:=ω))).aestronglyMeasurable 4
      (.of_forall fun z => (Real.norm_eq_abs _).trans_le (forecast_bound hN ht p z ω))

theorem forecast_total (hν : ν ≤ freeMeasure D) (hL : L.measure.real univ ≤ 1)
    (p l r : Level) :
    total ν L (forecast hN ht p) l r ≤ᵐ[law D]
      (law D)[total ν L (Y D) l r | past D p] := by
  let F (f : Trajectory) := envelope L ν (fun q => atTime q f) l r
  have hF : Measurable F := envelope_meas atTime_meas l r
  have he : (fun ω => F (trajectory hN ht ω)) = total ν L (Y D) l r := by
    funext ω
    unfold F total
    simp_rw [atTime_trajectory]
  have hi := ((score_control hN ht hν).total_mem hL l r).integrable (show 1≤(⊤:ℝ≥0∞) from le_top)
  have hp := trajectoryLaw_condExp hN ht p F hF (he.symm ▸ hi)
  rw [he] at hp
  filter_upwards [hp] with ω hω
  exact (envelope_average (P:=trajectoryLaw hN ht p ω) (ν:=ν) (L:=L)
    atTime_meas atTime_bound l r).trans_eq hω

theorem forecastDiff_total (hν : ν ≤ freeMeasure D) (hL : L.measure.real univ ≤ 1)
    (p p' l r : Level) :
    total ν L (forecastDiff hN ht p p') l r ≤ᵐ[law D] fun ω =>
      (law D)[total ν L (Y D) l r | past D p'] ω + (law D)[total ν L (Y D) l r | past D p] ω := by
  filter_upwards [forecast_total hN ht hν hL p' l r,forecast_total hN ht hν hL p l r] with ω h' h
  exact (envelope_sub (ν:=ν) (L:=L) (forecast_int hN ht p' ω) (forecast_int hN ht p ω) l r).trans
    (add_le_add h' h)

end
end SKSharp.Moving
