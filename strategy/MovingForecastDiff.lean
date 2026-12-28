module
public import MovingForecast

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

def forecast (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p q : Level) (ω : Point D) : ℝ :=
  ∫ f, atTime q f ∂trajectoryLaw hN ht p ω

theorem forecast_meas (p : Level) : Measurable (Function.uncurry (forecast hN ht p)) := by
  let K : Kernel (Level × Point D) Trajectory := (trajectoryLaw hN ht p).comap (Prod.snd (α := Level)) measurable_snd
  let G (z : (Level × Point D) × Trajectory) := atTime z.1.1 z.2
  have hG : Measurable G := atTime_meas.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (hG.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

theorem forecast_bound (p q : Level) (ω : Point D) : |forecast hN ht p q ω| ≤ 4 := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (.of_forall fun f =>
    (Real.norm_eq_abs _).trans_le (atTime_bound q f))).trans_eq (by rw [probReal_univ,mul_one])

theorem forecast_score (p q : Level) :
    forecast hN ht p q =ᵐ[law D] (law D)[Y D q | past D p] := by
  have h := trajectoryLaw_condExp hN ht p (atTime q) (atTime_meas.comp measurable_prodMk_left)
    (Integrable.of_bound ((atTime_meas.comp measurable_prodMk_left).comp
      (trajectory_meas hN ht)).aestronglyMeasurable 4 (.of_forall fun ω =>
        (Real.norm_eq_abs _).trans_le (atTime_bound q _)))
  simp only [atTime_trajectory] at h
  exact h

def forecastDiff (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p p' q : Level) (ω : Point D) :=
  forecast hN ht p' q ω - forecast hN ht p q ω

theorem forecastDiff_meas (p p' : Level) :
    Measurable (Function.uncurry (forecastDiff hN ht p p')) :=
  (forecast_meas hN ht p').sub (forecast_meas hN ht p)

theorem forecastDiff_bound (p p' q : Level) (ω : Point D) :
    |forecastDiff hN ht p p' q ω| ≤ 8 :=
  (abs_sub _ _).trans ((add_le_add (forecast_bound hN ht p' q ω)
    (forecast_bound hN ht p q ω)).trans_eq (by norm_num))

end
end SKSharp.Moving
