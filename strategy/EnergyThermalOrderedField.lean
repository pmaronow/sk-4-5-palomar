module
public import EnergyThermalOrderedIntegral

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def orderedPlanted (D : Trial) (β v : ℝ) (p q : Level) : ℝ :=
  weight v p*(laterScalarWeight D β p q*laterCovariance D p q)

theorem orderedPlanted_measurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {β v : ℝ} (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) (hv : 0 < v) :
    Measurable (Function.uncurry (orderedPlanted D β v)) := by
  have hW : Measurable (fun z : Level × Level => weight v z.1) := (thermalWeight_continuous hv).measurable.comp measurable_fst
  have hH := thermalH_measurable D β hβ hφ
  have hB := thermalB_measurable D β hβ hφ
  have hA : Measurable (fun z : Level × Level => cdf D z.2) :=
    (Paper.parisiCDF_measurable D.profile.val).comp (measurable_subtype_coe.comp measurable_snd)
  have hY := (laterCovariance_continuous D hN ht).measurable
  change Measurable (fun z : Level × Level => weight v z.1 *
    ((-thermalH D β z.1 z.2-cdf D z.2/2*thermalB D β z.1 z.2)*laterCovariance D z.1 z.2))
  exact hW.mul ((hH.neg.sub ((hA.div_const 2).mul hB)).mul hY)

theorem orderedPlanted_abs_le (D : Trial) {β v : ℝ} (hβ : β ≠ 0)
    (hφ : Monotone (varianceMap D)) (hv : 0 < v) {p q : Level} (hpq : p ≤ q) :
    |orderedPlanted D β v p q| ≤ (1/v^2)*((laterScalarConstant β+signedTripleConstant β/2)*8) := by
  let K := laterScalarConstant β+signedTripleConstant β/2
  have hK : 0 ≤ K := by unfold K; positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  have hW := thermalWeight_bound hv p
  have hφ' := (varianceMap D p).property.2
  have hS := (laterScalarWeight_abs_le D β hβ hφ hpq).trans (mul_le_of_le_one_right hK hφ')
  unfold orderedPlanted
  rw [abs_mul,abs_mul,abs_of_nonneg hW.1]
  exact mul_le_mul hW.2 (mul_le_mul hS (laterCovariance_abs_bound D p q) (abs_nonneg _) hK)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)

theorem orderedPlanted_fubini (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {β v : ℝ} (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) (hv : 0 < v) :
    (∫ q in cutoffBand v, ∫ p in Iio q, orderedPlanted D β v p q ∂freeMeasure D ∂freeMeasure D) =
      ∫ p in cutoffBand v, weight v p*(∫ q in Ioi p,
        laterScalarWeight D β p q*laterCovariance D p q ∂freeMeasure D) ∂freeMeasure D := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let F := fun p q : Level => laterScalarWeight D β p q*laterCovariance D p q
  have hL : Integrable (responseTriangle.indicator (fun z => weight v z.1*F z.1 z.2)) (ν.prod ν) := by
    have h := orderedPlanted_measurable D hN ht hβ hφ hv
    apply triangular_integrable_of_bounded (K:=(1/v^2)*((laterScalarConstant β+signedTripleConstant β/2)*8))
      (by positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β])
      (h.indicator responseTriangle_measurable)
    intro z hz
    exact orderedPlanted_abs_le D hβ hφ hv hz.le
  have hE : Integrable (responseTriangle.indicator (fun z : Level × Level => weight v z.2*(0:ℝ))) (ν.prod ν) := by
    simp only [mul_zero]
    exact (integrable_const (0:ℝ) (μ:=ν.prod ν)).indicator responseTriangle_measurable
  have h := weightedTwoOrders_integral hv hL (E:=fun _ _ => 0) hE
  simpa only [zero_mul,mul_zero,integral_zero,add_zero,F,orderedPlanted] using h.symm

end
end SKSharp.Thermal
