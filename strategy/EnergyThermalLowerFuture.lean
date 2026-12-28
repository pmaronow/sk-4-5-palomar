module
public import EnergyThermalFuturePrice

@[expose] public section

open Paper Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

theorem actualDiagonalFuture_le_of_span (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hφ : Monotone (varianceMap D)) (hβ : thermalBeta D ≠ 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hSpan : ∀ p u : Level, p ≤ u → (varianceMap D u:ℝ)-(varianceMap D p:ℝ) ≤ 4*((u:ℝ)-(p:ℝ)+ε))
    (p : Level) :
    (∫ u in Ioi p, coefficientSameFuture (thermalBeta D) (imageProfile D) (varianceMap D p)
      (varianceMap D u)*residualVariance D p u ∂freeMeasure D) ≤
      (4*(thermalBeta D)^2)*(diagonalFutureEnvelope D p+ε*longitudinal D p) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let β := thermalBeta D
  let V := residualVariance D p
  let H := fun u : Level => coefficientSameFuture β (imageProfile D) (varianceMap D p) (varianceMap D u)
  let K := 4*β^2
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
  have hv : IntegrableOn V (Ioi p) ν :=
    integrableOn_tail_of_bound p _ hV _ (fun u _ => by rw [abs_of_nonneg (ht₀ u)]; exact hb u)
  have hLower : (∫ u in Ioi p, H u*V u ∂ν) ≤
      K*((∫ u in Ioi p, ((u:ℝ)-(p:ℝ))*V u ∂ν)+ε*∫ u in Ioi p, V u ∂ν) := by
    rw [← integral_const_mul,← integral_add hg (hv.const_mul ε),← integral_const_mul]
    refine setIntegral_mono_on hf ((hg.add (hv.const_mul ε)).const_mul K) measurableSet_Ioi fun u hu => ?_
    have hH' := (coefficientSameFuture_le β hβ (imageProfile D) (hφ hu.le)).trans
      (mul_le_mul_of_nonneg_left (hSpan p u hu.le) (sq_nonneg β))
    have h := mul_le_mul_of_nonneg_right hH' (ht₀ u)
    exact h.trans_eq (by unfold K; ring)
  have hν₀ : ν.real univ ≤ 1 := by
    change (parisiFreeMeasure D.profile.val D.s univ).toReal ≤ 1
    rw [parisiFreeMeasure_univ,ENNReal.toReal_ofReal (by linarith only [D.floorRange.2])]
    linarith only [D.floorRange.1]
  have hJ : (∫ u in Ioi p, V u ∂ν) ≤ longitudinal D p := by
    have hJ₀ := native_longitudinal_nonneg D p
    calc
      _ ≤ ∫ _u in Ioi p, longitudinal D p ∂ν := by
        refine setIntegral_mono_on hv (integrable_const _) measurableSet_Ioi fun u hu => ?_
        unfold V
        rw [← longitudinal_eq_native D p]
        exact residualVariance_le hN ht hu.le
      _ = ν.real (Ioi p)*longitudinal D p := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ _ := mul_le_of_le_one_left hJ₀
        ((measureReal_mono (subset_univ _)).trans hν₀)
  exact hLower.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ hε)) (by unfold K; positivity))

theorem integratedWeightedJ_le_cutoffEnergy (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {v : ℝ} (hv : 0 < v) :
    (∫ p in cutoffBand v, weight v p*longitudinal D p ∂freeMeasure D) ≤
      (v^2)⁻¹*cutoffEnergy D (freeMeasure D) v := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hi : IntegrableOn (fun p => (v^2)⁻¹*(cutoffAmplitude D v p)^2) (cutoffBand v) ν :=
    ((cutoffAmplitudeMemLp D hN ht hv 2 (ν:=ν)).integrable_sq.const_mul ((v^2)⁻¹)).integrableOn
  have hW₀ (p : Level) : 0 ≤ weight v p*longitudinal D p :=
    mul_nonneg (thermalWeight_bound hv p).1 (native_longitudinal_nonneg D p)
  calc
    _ ≤ ∫ p in cutoffBand v, (v^2)⁻¹*(cutoffAmplitude D v p)^2 ∂ν := by
      apply setIntegral_mono_of_nonneg (fun p _ => hW₀ p) _ hi
      intro p hp
      have hJ := native_longitudinal_nonneg D p
      have hD := inv_anti₀ (sq_pos_of_pos hv) (pow_le_pow_left₀ hv.le (le_max_right (p:ℝ) v) 2)
      unfold cutoffAmplitude weight
      rw [mul_pow,Real.sq_sqrt hJ,div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) hJ).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul,← cutoffEnergy_eq_band D ν hv]

end
end SKSharp.Thermal
