module
public import EnergyThermalLowerCommon
public import EnergyThermalFuturePrice
public import ShortThermalRows

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

theorem integratedClockEnvelope_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {A C G v ε : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (hε : 0 ≤ ε)
    (hA : 0 < A) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hν : CutoffMassBound (freeMeasure D) v C)
    (hMean : ∀ p : Level, expectedSelfOverlap D p ≤ G*max (p:ℝ) v)
    (hCDF : ∀ q ∈ Icc (v/2) 1, A*q ≤ cdf D q) :
    let ν := freeMeasure D
    let I := cutoffEnergy D ν v
    (∫ q in cutoffBand v, ∫ u in Ioi q, ∫ p in Iio q, orderedClockEnvelope D v ε p q u ∂ν ∂ν ∂ν) ≤
      (6*C^2*√(resolutionPrice D A G)/√v)*√I*√C+ε*(C^2/v^2*I) := by
  intro ν I
  let f := fun (q u p : Level) => orderedCommonEnvelope D v p q u
  let g := fun (q u p : Level) => weight v p*|residualCovariance D p q u|
  let B := 4/v^2
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hB : 0 ≤ B := by unfold B; positivity
  have hg : Measurable (fun z : (Level × Level) × Level => g z.1.1 z.1.2 z.2) := by
    have hw : Measurable (fun z : (Level × Level) × Level => weight v z.2) :=
      (thermalWeight_continuous hv).measurable.comp measurable_snd
    have hs : Measurable (fun z : (Level × Level) × Level => ((z.2,z.1.1),z.1.2)) :=
      (measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd
    exact hw.mul ((residualCovariance_leftProduct_measurable D hN ht).comp hs).abs
  have hf : Measurable (fun z : (Level × Level) × Level => f z.1.1 z.1.2 z.2) := by
    have hm : Measurable (fun z : (Level × Level) × Level => (z.1.2:ℝ)-(z.2:ℝ)) :=
      (measurable_subtype_coe.comp measurable_fst.snd).sub (measurable_subtype_coe.comp measurable_snd)
    have he : (fun z : (Level × Level) × Level => f z.1.1 z.1.2 z.2) =
        fun z => ((z.1.2:ℝ)-(z.2:ℝ))*g z.1.1 z.1.2 z.2 := by ext z; unfold f g orderedCommonEnvelope; ring
    rw [he]
    exact hm.mul hg
  have hGb (q u p : Level) : |g q u p| ≤ B := by
    unfold g B
    rw [abs_mul,abs_of_nonneg (thermalWeight_bound hv p).1,abs_abs]
    exact (mul_le_mul (thermalWeight_bound hv p).2 (residualCovariance_abs_bound D p q u)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hFb (q u p : Level) : |f q u p| ≤ B := by
    have hΔ : |(u:ℝ)-(p:ℝ)| ≤ 1 := abs_le.mpr
      ⟨by linarith only [u.property.1,p.property.2],by linarith only [u.property.2,p.property.1]⟩
    have he : f q u p = ((u:ℝ)-(p:ℝ))*g q u p := by unfold f g orderedCommonEnvelope; ring
    rw [he,abs_mul]
    exact (mul_le_mul hΔ (hGb q u p) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hν₀ : ν.real univ ≤ 1 := by
    change (parisiFreeMeasure D.profile.val D.s univ).toReal ≤ 1
    rw [parisiFreeMeasure_univ,ENNReal.toReal_ofReal (by linarith only [D.floorRange.2])]
    linarith only [D.floorRange.1]
  have secInt (F : Level → Level → Level → ℝ)
      (hm : Measurable (fun z : (Level × Level) × Level => F z.1.1 z.1.2 z.2))
      (hb : ∀ q u p, |F q u p| ≤ B) :
      (∀ q u, IntegrableOn (F q u) (Iio q) ν) ∧
      (∀ q, IntegrableOn (fun u => ∫ p in Iio q, F q u p ∂ν) (Ioi q) ν) ∧
      IntegrableOn (fun q => ∫ u in Ioi q, ∫ p in Iio q, F q u p ∂ν ∂ν) (cutoffBand v) ν := by
    have hm' : Measurable (fun z : Level × Level => ∫ p in Iio z.1, F z.1 z.2 p ∂ν) :=
      measure_before_measurable ν Prod.fst measurable_fst _ hm
    have hb' (q u : Level) : |∫ p in Iio q, F q u p ∂ν| ≤ B := by
      have hbb : ∀ᵐ p ∂ν.restrict (Iio q), ‖F q u p‖ ≤ B := .of_forall fun p => by
        rw [Real.norm_eq_abs]
        exact hb q u p
      have hx := norm_integral_le_of_norm_le_const hbb
      rw [Real.norm_eq_abs,measureReal_restrict_apply_univ] at hx
      exact hx.trans (mul_le_of_le_one_right hB ((measureReal_mono (subset_univ _)).trans hν₀))
    have hm'' : Measurable (fun q => ∫ u in Ioi q, ∫ p in Iio q, F q u p ∂ν ∂ν) :=
      measure_tail_measurable ν id measurable_id _ hm'
    exact ⟨fun q u => integrableOn_of_abs_bound measurableSet_Iio
      (measurable_tail_section hm (q,u)) (fun p _ => hb q u p),
      fun q => integrableOn_of_abs_bound measurableSet_Ioi (measurable_tail_section hm' q) (fun u _ => hb' q u),
      integrableOn_of_abs_bound (cutoffBand_measurable v) hm''
        (fun q _ => freeTail_abs_le D q hB (fun u _ => hb' q u))⟩
  have hfi := secInt f hf hFb
  have hgi := secInt g hg hGb
  have hEq (q : Level) :
      (∫ u in Ioi q, ∫ p in Iio q, orderedClockEnvelope D v ε p q u ∂ν ∂ν) =
      (∫ u in Ioi q, ∫ p in Iio q, f q u p ∂ν ∂ν)+ε*(∫ u in Ioi q, ∫ p in Iio q, g q u p ∂ν ∂ν) := by
    have hp (u : Level) :
        (∫ p in Iio q, orderedClockEnvelope D v ε p q u ∂ν) =
          (∫ p in Iio q, f q u p ∂ν)+ε*(∫ p in Iio q, g q u p ∂ν) := by
      rw [← integral_const_mul,← integral_add (hfi.1 q u) ((hgi.1 q u).const_mul ε)]
      apply setIntegral_congr_fun measurableSet_Iio
      intro p _
      unfold orderedClockEnvelope f g orderedCommonEnvelope
      ring
    simp_rw [hp,integral_add (hfi.2.1 q) ((hgi.2.1 q).const_mul ε),integral_const_mul]
  simp_rw [hEq,integral_add hfi.2.2 (hgi.2.2.const_mul ε),integral_const_mul]
  exact add_le_add (integratedCommonKernel D hN ht hv hv₁ hC hν hA hG hMean hCDF)
    (mul_le_mul_of_nonneg_left (integratedCommonMissing D hN ht hv hv₁ hC hν) hε)

end
end SKSharp.Thermal
