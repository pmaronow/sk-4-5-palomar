module
public import MovingForecastDiff
public import EnergyMixedRead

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

theorem forecast_ae {p q : Level} (hp : p≤q) :
    forecast hN ht p q =ᵐ[law D] (law D)[fluctuation D q | past D p] := by
  have hξ : (law D)[xi D q | past D p] =ᵐ[law D] 0 :=
    (condExp_condExp_of_le (pastMono D hp) (pastLe hN ht q)).symm.trans
      ((condExp_congr_ae (Energy.xi_condExp_zero D hN ht q)).trans (.of_eq condExp_zero))
  have hY : Integrable (Y D q) (law D) :=
    Integrable.of_bound ((Y_meas D).comp (measurable_prodMk_left (x:=q))).aestronglyMeasurable 4
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (Y_bound D q ω))
  have hi : Integrable (xi D q) (law D) :=
    Integrable.of_bound ((xi_meas hN ht).comp (measurable_prodMk_left (x:=q))).aestronglyMeasurable 2
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (xi_bound D q ω))
  have he : fluctuation D q = Y D q - (2:ℝ) • xi D q := funext (fluctuation_eq D q)
  rw [he]
  refine (forecast_score hN ht p q).trans (EventuallyEq.symm ?_)
  refine (condExp_sub hY (hi.smul (2:ℝ)) (past D p)).trans ?_
  filter_upwards [hξ,condExp_smul (μ:=law D) (2:ℝ) (xi D q) (past D p)] with ω hξω hω
  rw [Pi.sub_apply,hω,Pi.smul_apply,hξω,Pi.zero_apply,smul_zero,sub_zero]

end
end SKSharp.Moving
