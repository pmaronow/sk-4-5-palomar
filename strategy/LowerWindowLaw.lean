module
public import LowerWindowMass
public import SKUpper.Definitions.Local.V.Window

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal NNReal

namespace SKSharp.LowerDensity
noncomputable section

def windowLaw (μ : Measure Level) (a h : ℝ) : Measure Level :=
  μ.withDensity (fun q => ENNReal.ofReal (tentWeight μ a h q))

theorem windowLaw_probability (μ : Measure Level) [IsFiniteMeasure μ] {a h : ℝ}
    (hh : 0 < h) (hm : 0 < tentMass μ a h) : IsProbabilityMeasure (windowLaw μ a h) := by
  have hκ : 0 ≤ tentWeight μ a h := fun q => div_nonneg (tent_nonneg a h q) hm.le
  have hi : Integrable (tentWeight μ a h) μ := by
    refine Integrable.of_bound (tentWeight_cont μ a h).aestronglyMeasurable
      (h/2/tentMass μ a h) (.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (hκ q)]
    exact div_le_div_of_nonneg_right (tent_le hh.le q) hm.le
  constructor
  rw [windowLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hκ),tentWeight_integral μ hm,ENNReal.ofReal_one]

def windowProb (μ : Measure Level) [IsFiniteMeasure μ] {a h : ℝ}
    (hh : 0 < h) (hm : 0 < tentMass μ a h) : ProbabilityMeasure Level :=
  ⟨windowLaw μ a h,windowLaw_probability μ hh hm⟩

theorem windowLaw_integral (μ : Measure Level) (a h : ℝ) (f : Level → ℝ) :
    (∫ q, f q ∂windowLaw μ a h) = ∫ q, tentWeight μ a h q * f q ∂μ := by
  let κ := tentWeight μ a h
  have hκ : 0 ≤ κ := fun q => div_nonneg (tent_nonneg a h q) (tentMass_nonneg μ a h)
  have hκn : Measurable (fun q => (κ q).toNNReal) :=
    (tentWeight_cont μ a h).measurable.real_toNNReal
  have he (q : Level) : ((κ q).toNNReal : ℝ) = κ q := Real.coe_toNNReal _ (hκ q)
  have hd : (fun q => ENNReal.ofReal (tentWeight μ a h q)) = fun q => ((κ q).toNNReal : ENNReal) :=
    funext fun q => by
      rw [← ENNReal.ofReal_coe_nnreal,he]
  rw [windowLaw,hd,integral_withDensity_eq_integral_smul hκn]
  apply integral_congr_ae
  exact .of_forall fun q => by
    change ((κ q).toNNReal:ℝ)*f q = tentWeight μ a h q * f q
    rw [he]

private theorem windowLaw_eq_restricted (μ : Measure Level) (a h : ℝ) :
    windowLaw μ a h =
      (μ.restrict ((Subtype.val : Level → ℝ) ⁻¹' Ioc a (a+h))).withDensity
        (fun q => ENNReal.ofReal (tentWeight μ a h q)) := by
  let T := ((Subtype.val : Level → ℝ) ⁻¹' Ioc a (a+h))
  have hT : MeasurableSet T := measurable_subtype_coe measurableSet_Ioc
  have he : (fun q => ENNReal.ofReal (tentWeight μ a h q)) =
      T.indicator (fun q => ENNReal.ofReal (tentWeight μ a h q)) := by
    funext q
    by_cases hq : q ∈ T
    · rw [indicator_of_mem hq]
    · rw [indicator_of_notMem hq]
      have hq' : (q:ℝ) ∉ Ioo a (a+h) := fun w => hq (Ioo_subset_Ioc_self w)
      simp only [tentWeight,tent_eq_zero hq',zero_div,ENNReal.ofReal_zero]
  exact (congrArg (fun f => μ.withDensity f) he).trans (withDensity_indicator hT _)

theorem windowLaw_support (μ : Measure Level) {a h : ℝ} :
    (windowLaw μ a h).support ⊆ (Subtype.val : Level → ℝ) ⁻¹' Icc a (a+h) := by
  let A := (Subtype.val : Level → ℝ) ⁻¹' Icc a (a+h)
  have hA : IsClosed A := isClosed_Icc.preimage continuous_subtype_val
  have hzero : windowLaw μ a h Aᶜ = 0 := by
    rw [windowLaw,withDensity_apply _ hA.measurableSet.compl]
    have h : (fun q => ENNReal.ofReal (tentWeight μ a h q)) =ᵐ[μ.restrict Aᶜ] fun _ => 0 := by
      filter_upwards [ae_restrict_mem (μ := μ) hA.measurableSet.compl] with q hq
      rw [tentWeight,tent_eq_zero (fun w => hq (Ioo_subset_Icc_self w)),zero_div,ENNReal.ofReal_zero]
    rw [lintegral_congr_ae h,lintegral_zero]
  exact Measure.support_subset_of_isClosed hA hzero

theorem windowLaw_map_le (μ : Measure Level) {a h k K : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hm : k*h^2/8 ≤ tentMass μ a h)
    (hν : (μ.map (Subtype.val : Level → ℝ)).restrict (Ioc a (a+h)) ≤
      ENNReal.ofReal K • volume.restrict (Ioc a (a+h))) :
    (windowLaw μ a h).map (Subtype.val : Level → ℝ) ≤
      (ENNReal.ofReal (4/(k*h)) * ENNReal.ofReal K) • volume.restrict (Ioc a (a+h)) := by
  let A := (Subtype.val : Level → ℝ) ⁻¹' Ioc a (a+h)
  let C := ENNReal.ofReal (4/(k*h))
  have hBound : windowLaw μ a h ≤ C • μ.restrict A := by
    rw [windowLaw_eq_restricted,← withDensity_const]
    exact withDensity_mono (.of_forall fun q => ENNReal.ofReal_le_ofReal
      (tentWeight_bounds μ hk hh hm q).2)
  have hb := Measure.map_mono hBound measurable_subtype_coe
  rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable,← Measure.restrict_map
    measurable_subtype_coe measurableSet_Ioc] at hb
  refine hb.trans ?_
  change C • ((μ.map (Subtype.val : Level → ℝ)).restrict (Ioc a (a+h))) ≤
    (C*ENNReal.ofReal K) • volume.restrict (Ioc a (a+h))
  rw [← smul_smul]
  intro S
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_right (hν S) C

end
end SKSharp.LowerDensity
