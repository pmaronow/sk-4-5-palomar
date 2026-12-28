module
public import EnergyRoughThermal

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem freeCDF_inv_sq_integral (D : Trial) :
    (∫ q : Level, ((cdf D q)⁻¹)^2 ∂freeMeasure D) ≤ D.s⁻¹ := by
  let ν := freeMeasure D
  let η := freeRanks D.s
  let Q := freeQuantile D
  have hs := D.floorRange.1
  have hs₁ : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
  have hQ : Measurable Q := parisiFreeQuantile_measurable _ _
  have hmap : η.map Q = ν := parisiFreeQuantile_printed_open_map _ _
  have hpos (q : Level) : 0 < cdf D q := hs.trans_le (parisiCDF_floor_at_overlap _ _ D.profile.property q)
  have hc : Measurable (fun q : Level => ((cdf D q)⁻¹)^2) :=
    (((Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe).inv).pow_const 2
  have hi : Integrable (fun q : Level => ((cdf D q)⁻¹)^2) ν := by
    let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
    refine Integrable.of_bound hc.aestronglyMeasurable (D.s⁻¹^2) (.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos q).le)
      (inv_anti₀ hs (parisiCDF_floor_at_overlap _ _ D.profile.property q)) 2
  let f (w : ℝ) := ((w+D.s)⁻¹)^2
  have hf : ContinuousOn f (Icc 0 (1-D.s)) :=
    ((continuous_id.add continuous_const).continuousOn.inv₀
      (fun w hw => (add_pos_of_nonneg_of_pos hw.1 hs).ne')).pow 2
  have hfi : Integrable f η := hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hLower : ∀ᵐ w ∂η, ((cdf D (Q w))⁻¹)^2 ≤ f w := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0:ℝ)) (b := 1-D.s))] with w hw
    apply pow_le_pow_left₀ (inv_nonneg.mpr (hpos _).le) _ 2
    apply inv_anti₀ (add_pos hw.1 hs)
    rw [add_comm w D.s]
    exact parisiFreeQuantile_printed_cumulative D.profile.val D.s ⟨hs.le,hs₁⟩ hw
  have hAnalytic : (∫ w, f w ∂η) = D.s⁻¹-1 := by
    change (∫ w in Ioo (0:ℝ) (1-D.s), ((w+D.s)⁻¹)^2) = _
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (sub_nonneg.mpr hs₁)]
    rw [intervalIntegral.integral_comp_add_right (fun w : ℝ => (w⁻¹)^2) D.s,zero_add,sub_add_cancel]
    calc
      _ = ∫ w in D.s..1, w^(-2:ℝ) := by
        apply intervalIntegral.integral_congr
        intro w hw
        have hw₀ : 0 ≤ w := hs.le.trans (by rw [uIcc_of_le hs₁] at hw; exact hw.1)
        change (w⁻¹)^2 = w^(-(2:ℝ))
        rw [Real.rpow_neg hw₀,Real.rpow_two,inv_pow]
      _ = _ := by
        rw [integral_rpow (Or.inr ⟨by norm_num,by
          rw [uIcc_of_le hs₁]; exact fun hw => hs.not_ge hw.1⟩)]
        have he : (-2:ℝ)+1 = -1 := by norm_num
        simp only [he,Real.rpow_neg_one,inv_one]
        ring
  change (∫ q, ((cdf D q)⁻¹)^2 ∂ν) ≤ D.s⁻¹
  rw [← hmap,integral_map hQ.aemeasurable hc.aestronglyMeasurable]
  rw [← hmap] at hi
  exact (integral_mono_ae (hi.comp_measurable hQ) hfi hLower).trans
    (hAnalytic.trans_le (sub_le_self _ zero_le_one))

theorem thermalSquare_full_price (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {B : ℝ} (hB : 0 ≤ B)
    (hPoint : ∀ q ∈ freeSupport D, physicalThermalSquare D q ≤
      B/(clockMass D.N D.β D.ρ*cdf D q^2)) :
    (∫ q, physicalThermalSquare D q ∂freeMeasure D) ≤ B/(clockMass D.N D.β D.ρ*D.s) := by
  let ν := freeMeasure D
  let M := clockMass D.N D.β D.ρ
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let V (q : Level) := (B/M)*((cdf D q)⁻¹)^2
  have hM := Energy.clockMass_pos D ht
  have hpos (q : Level) : 0 < cdf D q :=
    D.floorRange.1.trans_le (parisiCDF_floor_at_overlap _ _ D.profile.property q)
  have hI : Integrable V ν := by
    have hm : Measurable (fun q : Level => ((cdf D q)⁻¹)^2) :=
      (((Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe).inv).pow_const 2
    have hC : Integrable (fun q : Level => ((cdf D q)⁻¹)^2) ν := by
      refine Integrable.of_bound hm.aestronglyMeasurable (D.s⁻¹^2) (.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos q).le)
        (inv_anti₀ D.floorRange.1 (parisiCDF_floor_at_overlap _ _ D.profile.property q)) 2
    exact hC.const_mul _
  have hUpper : ∀ᵐ q ∂ν, physicalThermalSquare D q ≤ V q := by
    filter_upwards [Measure.support_mem_ae (μ := ν)] with q hq
    refine (hPoint q hq).trans_eq ?_
    unfold V M
    field_simp [(hpos q).ne',hM.ne']
  calc
    _ ≤ ∫ q,V q ∂ν := integral_mono_ae (Energy.physicalThermalSquare_integrable D hN ht ν) hI hUpper
    _ ≤ (B/M)*D.s⁻¹ := by
      rw [show V = fun q : Level => (B/M)*((cdf D q)⁻¹)^2 from rfl,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (freeCDF_inv_sq_integral D) (div_nonneg hB hM.le)
    _ = _ := by unfold M; ring

end
end SKSharp.UpperFlank
