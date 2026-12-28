module
public import EnergyThermalOrderedIntegral

@[expose] public section

open Paper Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

def diagonalFutureEnvelope (D : Trial) (p : Level) : ℝ :=
  ∫ u in Ioi p, ((u:ℝ)-(p:ℝ))*residualVariance D p u ∂freeMeasure D

theorem residualVariance_eq_covariance (D : Trial) (p u : Level) :
    residualVariance D p u = residualCovariance D p p u := by
  unfold residualVariance residualCovariance
  simp only [pow_two]

theorem residualVariance_joint_measurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Measurable (fun z : Level × Level => residualVariance D z.1 z.2) := by
  let f : Level × Level → Level × Level × Level := fun z => (z.1,z.1,z.2)
  have hf : Continuous f := continuous_fst.prodMk (continuous_fst.prodMk continuous_snd)
  have h := ((residualCovariance_continuous D hN ht).comp hf).measurable
  change Measurable (fun z : Level × Level => residualCovariance D z.1 z.1 z.2) at h
  simp_rw [← residualVariance_eq_covariance] at h
  exact h

theorem diagonalFutureEnvelope_nonneg (D : Trial) (p : Level) : 0 ≤ diagonalFutureEnvelope D p := by
  unfold diagonalFutureEnvelope
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg (sub_nonneg.mpr hu.le) (residualVariance_nonneg D p u)

theorem weightedDiagonalFutureEnvelope_integrableOn (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun p : Level => weight v p*diagonalFutureEnvelope D p) (cutoffBand v) (freeMeasure D) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let F := fun p u : Level => weight v p*(((u:ℝ)-(p:ℝ))*residualVariance D p u)
  have hW : Measurable (fun z : Level × Level => weight v z.1) :=
    (thermalWeight_continuous hv).measurable.comp measurable_fst
  have hΔ : Measurable (fun z : Level × Level => (z.2:ℝ)-(z.1:ℝ)) :=
    (measurable_subtype_coe.comp measurable_snd).sub (measurable_subtype_coe.comp measurable_fst)
  have hM : Measurable (fun z : Level × Level => F z.1 z.2) := hW.mul (hΔ.mul (residualVariance_joint_measurable D hN ht))
  have hi := integrableOn_after_of_abs_bound (ν:=ν) (f:=F) (cutoffBand_measurable v) hM
    (show 0 ≤ (1/v^2)*4 by positivity) (fun p _ u hu => by
      have hV := residualVariance_nonneg D p u
      have hD : 0 ≤ (u:ℝ)-(p:ℝ) := sub_nonneg.mpr hu.le
      have hD' : (u:ℝ)-(p:ℝ) ≤ 1 := (sub_le_self _ p.property.1).trans u.property.2
      have hV' : residualVariance D p u ≤ 4 := by
        rw [residualVariance_eq_covariance]
        exact (le_abs_self _).trans (residualCovariance_abs_bound D p p u)
      unfold F
      rw [abs_of_nonneg (mul_nonneg (thermalWeight_bound hv p).1 (mul_nonneg hD hV))]
      exact mul_le_mul (thermalWeight_bound hv p).2 ((mul_le_mul hD' hV' hV zero_le_one).trans_eq (one_mul _))
        (mul_nonneg hD hV) (by positivity))
  simpa only [F,diagonalFutureEnvelope,integral_const_mul] using hi

theorem coefficientSameFuture_abs_le (β : ℝ) (μ : Paper.ParisiMeasure) {p u : Level} (hpu : p ≤ u) :
    |coefficientSameFuture β μ p u| ≤ 3 := by
  let m := scalarPathMagnetization β μ p
  let k := fun ω => scalarFutureVariance β μ p u (scalarField β μ p ω)
  let F := fun ω => Paper.parisiHessian β μ (p,scalarField β μ p ω)*(k ω-2*m ω^2)
  have hF (ω : BrownianSample) : ‖F ω‖ ≤ 3 := by
    have hV := scalarFutureVariance_between β μ hpu (scalarField β μ p ω)
    have hM : |m ω| ≤ 1 := magField_bound β μ p _
    have hM₂ : m ω^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (m ω)) hM 2
    have hD : |k ω-2*m ω^2| ≤ 3 := by
      have hK₀ : 0 ≤ k ω := hV.1
      have hK₁ : k ω ≤ 1 := hV.2
      exact abs_le.mpr ⟨by linarith only [hK₀,hM₂],by linarith only [hK₁,sq_nonneg (m ω)]⟩
    unfold F
    rw [norm_mul,Real.norm_eq_abs (k ω-2*m ω^2)]
    exact (mul_le_mul (norm_parisiHessian_le_one_all β μ _) hD (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h := norm_integral_le_of_norm_le_const (μ:=canonicalBrownianMeasure) (.of_forall hF)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one,coefficientSameFuture,F,k,m] using h

theorem actualDiagonalFuture_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hClock : VarianceClockGeometry D) (hβ : thermalBeta D ≠ 0) (p : Level) :
    (∫ u in Ioi p, coefficientSameFuture (thermalBeta D) (imageProfile D) (varianceMap D p)
      (varianceMap D u)*residualVariance D p u ∂freeMeasure D) ≤
      (4*(thermalBeta D)^2)*diagonalFutureEnvelope D p := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let β := thermalBeta D
  let V := residualVariance D p
  let H := fun u : Level => coefficientSameFuture β (imageProfile D) (varianceMap D p) (varianceMap D u)
  let K := 4*β^2
  have hφ := hClock.2.2.2.2.1.monotone
  have hV := measurable_tail_section (residualVariance_joint_measurable D hN ht) p
  have hH : Measurable H := by
    have hM : Measurable (fun u : Level => (varianceMap D p,varianceMap D u)) :=
      measurable_const.prodMk hφ.measurable
    have hF := (coefficientSameFuture_joint_measurable β hβ (imageProfile D)).comp hM
    exact hF
  have hb (u : Level) : V u ≤ 4 := by
    unfold V
    rw [residualVariance_eq_covariance]
    exact (le_abs_self _).trans (residualCovariance_abs_bound D p p u)
  have ht₀ (u : Level) : 0 ≤ V u := residualVariance_nonneg D p u
  have hf : IntegrableOn (fun u => H u*V u) (Ioi p) ν := by
    refine integrableOn_tail_of_bound p _ (hH.mul hV) 12 fun u hu => ?_
    rw [abs_mul,abs_of_nonneg (ht₀ u)]
    exact (mul_le_mul (coefficientSameFuture_abs_le β (imageProfile D) (hφ hu.le)) (hb u) (ht₀ u)
      (by norm_num)).trans_eq (by norm_num)
  have hT : Measurable (fun u : Level => ((u:ℝ)-(p:ℝ))*V u) :=
    (measurable_subtype_coe.sub measurable_const).mul hV
  have hg : IntegrableOn (fun u : Level => ((u:ℝ)-(p:ℝ))*V u) (Ioi p) ν := by
    refine integrableOn_tail_of_bound p _ hT 4 fun u hu => ?_
    have hD : 0 ≤ (u:ℝ)-(p:ℝ) := sub_nonneg.mpr hu.le
    rw [abs_of_nonneg (mul_nonneg hD (ht₀ u))]
    exact (mul_le_mul ((sub_le_self _ p.property.1).trans u.property.2) (hb u) (ht₀ u) zero_le_one).trans_eq (one_mul _)
  change (∫ u in Ioi p, H u*V u ∂ν) ≤ K*(∫ u in Ioi p, ((u:ℝ)-(p:ℝ))*V u ∂ν)
  rw [← integral_const_mul]
  refine setIntegral_mono_on hf (hg.const_mul K) measurableSet_Ioi fun u hu => ?_
  have hH' := (coefficientSameFuture_le β hβ (imageProfile D) (hφ hu.le)).trans
    (mul_le_mul_of_nonneg_left (cutoff_clockSpan D hClock hu.le) (sq_nonneg β))
  have h := mul_le_mul_of_nonneg_right hH' (ht₀ u)
  exact h.trans_eq (by unfold K; ring)

end
end SKSharp.Thermal
