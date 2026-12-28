module
public import ShortThermalResponseData
public import ShortThermalOrderedMeas

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.Thermal
noncomputable section

theorem thermalWeight_continuous {v : ℝ} (hv : 0 < v) : Continuous (fun p : Level => weight v p) := by
  unfold weight
  exact ((taper_continuous hv).comp continuous_subtype_val).pow 2 |>.div
    ((continuous_subtype_val.max continuous_const).pow 2)
    (fun p => (sq_pos_of_pos (hv.trans_le (le_max_right (p:ℝ) v))).ne')

theorem thermalWeight_bound {v : ℝ} (hv : 0 < v) (p : Level) : 0 ≤ weight v p ∧ weight v p ≤ 1/v^2 := by
  have h := taperBounds hv (le_refl (p:ℝ))
  have hp := hv.trans_le (le_max_right (p:ℝ) v)
  unfold weight
  constructor
  · positivity
  · exact div_le_div₀ zero_le_one (by simpa only [one_pow] using pow_le_pow_left₀ h.1 h.2.2 2)
      (sq_pos_of_pos hv) (pow_le_pow_left₀ hv.le (le_max_right _ _) 2)

theorem freeTail_abs_le (D : Trial) (q : Level) {f : Level → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ u ∈ Ioi q, |f u| ≤ K) : |∫ u in Ioi q, f u ∂freeMeasure D| ≤ K := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hb' : ∀ᵐ u ∂(freeMeasure D).restrict (Ioi q), ‖f u‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa only [Real.norm_eq_abs] using hb u hu
  have ht := norm_integral_le_of_norm_le_const hb'
  rw [Real.norm_eq_abs,measureReal_restrict_apply_univ,freeMeasure_tailMass] at ht
  exact ht.trans (mul_le_of_le_one_right hK (sub_le_self _ (Paper.parisiCDF_nonneg _ _)))

variable (D : Trial) (β : ℝ)

def thermalLaterPair (p q : Level) : ℝ :=
  laterResponse D (freeMeasure D) (cdf D q) (thermalA D β p q) (thermalB D β p q) (thermalC D β p q) p q

def thermalEarlierPair (p q : Level) : ℝ :=
  earlierResponse D (freeMeasure D) (thermalH D β p q) (thermalE D β p q) p q

theorem thermalLaterPair_triangle (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) {v : ℝ} (hv : 0 < v) :
    Measurable (responseTriangle.indicator (fun z => weight v z.1 * thermalLaterPair D β z.1 z.2)) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have ha : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  exact laterResponse_triangle_measurable D hN ht (freeMeasure D) _ _ _ _ _ ha
    (thermalA_measurable D β hβ hφ) (thermalB_measurable D β hβ hφ)
    (thermalC_measurable D β hβ hφ) (thermalWeight_continuous hv).measurable

theorem thermalEarlierPair_measurable (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) :
    Measurable (Function.uncurry (thermalEarlierPair D β)) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  exact earlierResponse_joint_measurable D hN ht (freeMeasure D) _ _
    (thermalH_measurable D β hβ hφ) (thermalE_measurable D β hβ hφ)

theorem measurable_tail_section {A : Type*} [MeasurableSpace A] {f : A × Level → ℝ}
    (hf : Measurable f) (a : A) : Measurable (fun q => f (a,q)) :=
  hf.comp (measurable_const.prodMk measurable_id)

theorem integrableOn_tail_of_bound {ν : Measure Level} [IsFiniteMeasure ν] (q : Level)
    (f : Level → ℝ) (hf : Measurable f) (K : ℝ) (hb : ∀ u ∈ Ioi q, |f u| ≤ K) :
    IntegrableOn f (Ioi q) ν := by
  apply Integrable.of_bound hf.aestronglyMeasurable K
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (Real.norm_eq_abs _).trans_le (hb u hu)

theorem thermalC_integrableOn (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) {p q : Level} (hpq : p ≤ q) :
    IntegrableOn (thermalC D β p q) (Ioi q) (freeMeasure D) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  refine integrableOn_tail_of_bound q _ (measurable_tail_section (thermalC_measurable D β hβ hφ) (p,q))
    (signedTripleConstant β*(varianceMap D p:ℝ)) ?_
  intro u hu
  exact thermalC_abs_le D β hβ hφ hpq hu.le

theorem thermalC_residual_integrableOn (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) {p q : Level} (hpq : p ≤ q) :
    IntegrableOn (fun u => thermalC D β p q u * residualCovariance D p q u) (Ioi q) (freeMeasure D) := by
  let m : Level → Level × Level × Level := fun u => (p,q,u)
  have hm : Continuous m := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hR : Measurable (residualCovariance D p q) :=
    ((residualCovariance_continuous D hN ht).comp hm).measurable
  exact (thermalC_integrableOn D β hβ hφ hpq).mul_bdd hR.aestronglyMeasurable
    (.of_forall fun u => by rw [Real.norm_eq_abs]; exact residualCovariance_abs_bound D p q u)

theorem thermalE_residual_integrableOn (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) {p q : Level} (hpq : p ≤ q) :
    IntegrableOn (fun u => thermalE D β p q u * residualCovariance D p q u) (Ioi q) (freeMeasure D) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let m : Level → Level × Level × Level := fun u => (p,q,u)
  have hm : Continuous m := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hE : Measurable (thermalE D β p q) := measurable_tail_section (thermalE_measurable D β hβ hφ) (p,q)
  have hR : Measurable (residualCovariance D p q) :=
    ((residualCovariance_continuous D hN ht).comp hm).measurable
  have hi : IntegrableOn (thermalE D β p q) (Ioi q) (freeMeasure D) :=
    integrableOn_tail_of_bound q _ hE (2*signedTripleConstant β*(varianceMap D p:ℝ)) (fun _ hu => thermalE_abs_le D β hβ hφ hpq hu.le)
  exact hi.mul_bdd hR.aestronglyMeasurable
    (.of_forall fun u => by rw [Real.norm_eq_abs]; exact residualCovariance_abs_bound D p q u)

end
end SKSharp.Thermal
