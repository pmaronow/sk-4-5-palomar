module
public import ShortThermalCoefficientRegularity
public import ShortThermalLaterRows

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.Thermal
noncomputable section

def laterScalarWeight (D : Trial) (β : ℝ) (p q : Level) : ℝ :=
  let μ := imageProfile D
  let φ := varianceMap D
  (-coefficientH β μ (φ p) (φ q)) - (cdf D q / 2) * coefficientB β μ (φ p) (φ q)

def twigScalarWeight (D : Trial) (β : ℝ) (p t q : Level) : ℝ :=
  coefficientD β (imageProfile D) (varianceMap D p) (varianceMap D t) (varianceMap D q)

def thermalLaterField (D : Trial) (β : ℝ) (p : Level) : ℝ :=
  (∫ q in Ioi p, laterScalarWeight D β p q * laterCovariance D p q ∂freeMeasure D) +
    (1/2:ℝ)*(∫ t in Ioi p, ∫ q in Ioi t, twigScalarWeight D β p t q * laterTwig D p t q
      ∂freeMeasure D ∂freeMeasure D)

def laterScalarConstant (β : ℝ) : ℝ := 15*Real.exp (β^2)*scalarFieldSquareConstant β

set_option maxHeartbeats 1000000 in
theorem laterScalarWeight_measurable (D : Trial) (β : ℝ) (hβ : β ≠ 0)
    (hφ : Monotone (varianceMap D)) (p : Level) : Measurable (laterScalarWeight D β p) := by
  let A : Level → Level × Level := fun q => (varianceMap D p,varianceMap D q)
  have hA : Measurable A := measurable_const.prodMk hφ.measurable
  have hCDF : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  exact ((coefficientH_joint_measurable β hβ (imageProfile D)).comp hA).neg.sub
    ((hCDF.div_const 2).mul ((coefficientB_joint_measurable β hβ (imageProfile D)).comp hA))

set_option maxHeartbeats 1200000 in
theorem twigScalarWeight_measurable (D : Trial) (β : ℝ) (hβ : β ≠ 0)
    (hφ : Monotone (varianceMap D)) (p t : Level) : Measurable (twigScalarWeight D β p t) :=
  (coefficientD_joint_measurable β hβ (imageProfile D)).comp
    (show Measurable (fun q : Level => (varianceMap D p,varianceMap D t,varianceMap D q)) from
      measurable_const.prodMk (measurable_const.prodMk hφ.measurable))

theorem laterScalarWeight_abs_le (D : Trial) (β : ℝ) (hβ : β ≠ 0)
    (hφ : Monotone (varianceMap D)) {p q : Level} (hpq : p ≤ q) :
    |laterScalarWeight D β p q| ≤ (laterScalarConstant β+signedTripleConstant β/2)*(varianceMap D p:ℝ) := by
  let φ := varianceMap D
  let μ := imageProfile D
  have h0 : 0 ≤ cdf D q := Paper.parisiCDF_nonneg _ _
  have h1 : cdf D q ≤ 1 := Paper.parisiCDF_le_one _ _
  change |(-coefficientH β μ (φ p) (φ q)) - (cdf D q / 2) * coefficientB β μ (φ p) (φ q)| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_mul,abs_of_nonneg (div_nonneg h0 (by norm_num))]
  have hB : (cdf D q / 2)*|coefficientB β μ (φ p) (φ q)| ≤
      (1/2)*(signedTripleConstant β*(φ p:ℝ)) :=
    mul_le_mul (by linarith only [h1]) (coefficientB_abs_le β hβ μ (hφ hpq))
      (abs_nonneg _) (by norm_num)
  calc
    _ ≤ laterScalarConstant β*(φ p:ℝ) + (1/2)*(signedTripleConstant β*(φ p:ℝ)) :=
      add_le_add (coefficientH_abs_le β hβ μ (hφ hpq)) hB
    _ = _ := by ring

set_option maxHeartbeats 1050000 in
theorem thermalLaterField_abs_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (β : ℝ) (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) {v : ℝ} {p : Level} (hp : p ∈ cutoffBand v) :
    |thermalLaterField D β p| ≤
      2*(laterScalarConstant β+signedTripleConstant β)*(varianceMap D p:ℝ) *
        √(longitudinal D p)*√(bandScoreEnergy D v) := by
  let K₁ := (laterScalarConstant β+signedTripleConstant β/2)*(varianceMap D p:ℝ)
  let K₂ := signedTripleConstant β*(varianceMap D p:ℝ)
  let f := (Ioi p).indicator (laterScalarWeight D β p)
  let k := fun t : Level => if p<t then (Ioi t).indicator (twigScalarWeight D β p t) else 0
  have hK₁ : 0 ≤ K₁ := by
    have h := (varianceMap D p).property.1
    unfold K₁ laterScalarConstant signedTripleConstant scalarFieldSquareConstant
    positivity
  have hK₂ : 0 ≤ K₂ := by
    have h := (varianceMap D p).property.1
    unfold K₂ signedTripleConstant scalarFieldSquareConstant
    positivity
  have hf : Measurable f := (laterScalarWeight_measurable D β hβ hφ p).indicator measurableSet_Ioi
  have hk (t : Level) : Measurable (k t) := by
    unfold k
    split_ifs
    · exact (twigScalarWeight_measurable D β hβ hφ p t).indicator measurableSet_Ioi
    · exact measurable_const
  have hbf (q : Level) : |f q| ≤ K₁ := by
    by_cases hq : q ∈ Ioi p
    · rw [show f q = _ from indicator_of_mem hq _]
      exact laterScalarWeight_abs_le D β hβ hφ hq.le
    · rw [show f q = 0 from indicator_of_notMem hq _,abs_zero]
      exact hK₁
  have hbk (t q : Level) : |k t q| ≤ K₂ := by
    unfold k
    split_ifs with hpt
    · by_cases hq : q ∈ Ioi t
      · rw [indicator_of_mem hq]
        exact coefficientD_abs_le β hβ (imageProfile D) (hφ hpt.le) (hφ hq.le)
      · rwa [indicator_of_notMem hq,abs_zero]
    · rwa [Pi.zero_apply,abs_zero]
  have h := laterRows_price D hN ht hp hf hK₁ hbf hk hK₂ hbk
  have e₁ : (∫ q in Ioi p, f q*laterCovariance D p q ∂freeMeasure D) =
      ∫ q in Ioi p, laterScalarWeight D β p q * laterCovariance D p q ∂freeMeasure D := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    change f q * laterCovariance D p q = _
    rw [show f q = _ from indicator_of_mem hq _]
  have e₂ : (∫ t in Ioi p, ∫ q in Ioi t, k t q*laterTwig D p t q ∂freeMeasure D ∂freeMeasure D) =
      ∫ t in Ioi p, ∫ q in Ioi t, twigScalarWeight D β p t q * laterTwig D p t q ∂freeMeasure D ∂freeMeasure D := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht' => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    simp only [k,ite_eq_left (show p<t from ht'),indicator_of_mem hq]
  rw [e₁,e₂,freeMeasure_tailMass] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ ≤ 2*K₁+K₂ := by
      refine add_le_add_right ?_ _
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Paper.parisiCDF_nonneg D.profile.val p))
        hK₂).trans_eq (mul_one K₂)
    _ = _ := by unfold K₁ K₂; ring

end
end SKSharp.Thermal
