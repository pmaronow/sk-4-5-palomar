module
public import EnergyThermalOrderedField

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem weightedEarlierPair_integrableOn (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {β v : ℝ} (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) (hv : 0 < v) :
    IntegrableOn (fun q : Level => weight v q*(∫ p in Iio q, thermalEarlierPair D β p q ∂freeMeasure D))
      (cutoffBand v) (freeMeasure D) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let F := fun q p : Level => weight v q*thermalEarlierPair D β p q
  let K := (1/v^2)*(4*laterScalarConstant β+8*signedTripleConstant β)
  have hK' : 0 ≤ 4*laterScalarConstant β+8*signedTripleConstant β := by
    positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  have hK : 0 ≤ K := by unfold K; positivity
  have hW : Measurable (fun z : Level × Level => weight v z.1) :=
    (thermalWeight_continuous hv).measurable.comp measurable_fst
  have hm : Measurable (fun z : Level × Level => F z.1 z.2) :=
    by
      have hSwap : Measurable (fun z : Level × Level => (z.2,z.1)) := measurable_swap
      have hE := (thermalEarlierPair_measurable D β hN ht hβ hφ).comp hSwap
      exact hW.mul hE
  have hi : IntegrableOn (fun q => ∫ p in Iio q, F q p ∂ν) (cutoffBand v) ν := by
    refine integrableOn_before_of_abs_bound (f:=F) (cutoffBand_measurable v) hm hK fun q _ p hp => ?_
    unfold F
    rw [abs_mul,abs_of_nonneg (thermalWeight_bound hv q).1]
    exact mul_le_mul (thermalWeight_bound hv q).2 (thermalEarlierPair_abs_le D β hβ hφ hp.le)
      (abs_nonneg _) (by positivity)
  simpa only [F,integral_const_mul] using hi

theorem weightedLaterPair_integrableOn (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {β v : ℝ} (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) (hv : 0 < v) :
    IntegrableOn (fun p : Level => weight v p*(∫ q in Ioi p, thermalLaterPair D β p q ∂freeMeasure D))
      (cutoffBand v) (freeMeasure D) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let F := fun z : Level × Level => weight v z.1*thermalLaterPair D β z.1 z.2
  let G := responseTriangle.indicator F
  let K := (1/v^2)*(12+32*signedTripleConstant β)
  have hK : 0 ≤ K := by unfold K; positivity [signedTripleConstant_nonneg β]
  have hm : Measurable G := thermalLaterPair_triangle D β hN ht hβ hφ hv
  have hi := integrableOn_after_of_abs_bound (ν:=ν) (f:=fun p q => G (p,q)) (cutoffBand_measurable v) hm hK (fun p _ q hq => by
    unfold G F
    rw [indicator_of_mem (show (p,q) ∈ responseTriangle from hq),abs_mul,abs_of_nonneg (thermalWeight_bound hv p).1]
    exact mul_le_mul (thermalWeight_bound hv p).2 (thermalLaterPair_abs_le D β hN ht hβ hφ hq.le)
      (abs_nonneg _) (by positivity [signedTripleConstant_nonneg β]))
  refine hi.congr_fun (fun p _ => ?_) (cutoffBand_measurable v)
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun q hq => indicator_of_mem (show (p,q) ∈ responseTriangle from hq) _

theorem weightedTwig_integrableOn (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {β v : ℝ} (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) (hv : 0 < v) :
    IntegrableOn (fun p : Level => weight v p*thermalTwigField D β p) (cutoffBand v) (freeMeasure D) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  apply integrableOn_of_abs_bound (K:=(1/v^2)*(8*signedTripleConstant β)) (cutoffBand_measurable v)
    ((thermalWeight_continuous hv).measurable.mul (thermalTwigField_measurable D hN ht hβ hφ))
  intro p _
  change |weight v p * thermalTwigField D β p| ≤ _
  rw [abs_mul,abs_of_nonneg (thermalWeight_bound hv p).1]
  exact mul_le_mul (thermalWeight_bound hv p).2 (thermalTwigField_abs_le D hN ht hβ hφ p)
    (abs_nonneg _) (by positivity)

end
end SKSharp.Thermal
