module
public import ShortThermalNativeLaterPrice
public import ShortThermalContinuity

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup Paper

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial) (β : ℝ)

def thermalA (p q : Level) : ℝ :=
  coefficientA β (imageProfile D) (varianceMap D p) (varianceMap D q)

def thermalB (p q : Level) : ℝ :=
  coefficientB β (imageProfile D) (varianceMap D p) (varianceMap D q)

def thermalH (p q : Level) : ℝ :=
  coefficientH β (imageProfile D) (varianceMap D p) (varianceMap D q)

def thermalC (p q u : Level) : ℝ :=
  coefficientC β (imageProfile D) (varianceMap D p) (varianceMap D q) (varianceMap D u)

def thermalE (p q u : Level) : ℝ :=
  coefficientE β (imageProfile D) (varianceMap D p) (varianceMap D q) (varianceMap D u)

theorem measurePair_clock (φ : Level → Level) (hφ : Measurable φ) :
    Measurable (fun z : Level × Level => (φ z.1,φ z.2)) :=
  (hφ.comp measurable_fst).prodMk (hφ.comp measurable_snd)

theorem measureTriple_clock (φ : Level → Level) (hφ : Measurable φ) :
    Measurable (fun z : (Level × Level) × Level => (φ z.1.1,φ z.1.2,φ z.2)) :=
  (hφ.comp measurable_fst.fst).prodMk
    ((hφ.comp measurable_fst.snd).prodMk (hφ.comp measurable_snd))

variable (hβ : β ≠ 0) (hφ : Monotone (varianceMap D))

include hβ hφ

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem thermalA_measurable : Measurable (Function.uncurry (thermalA D β)) := by
  change Measurable ((fun z : Level × Level => coefficientA β (imageProfile D) z.1 z.2) ∘
    (fun z : Level × Level => (varianceMap D z.1,varianceMap D z.2)))
  exact (coefficientA_joint_measurable β hβ (imageProfile D)).comp (measurePair_clock (varianceMap D) hφ.measurable)

theorem thermalB_measurable : Measurable (Function.uncurry (thermalB D β)) := by
  change Measurable ((fun z : Level × Level => coefficientB β (imageProfile D) z.1 z.2) ∘
    (fun z : Level × Level => (varianceMap D z.1,varianceMap D z.2)))
  exact (coefficientB_joint_measurable β hβ (imageProfile D)).comp (measurePair_clock (varianceMap D) hφ.measurable)

theorem thermalH_measurable : Measurable (Function.uncurry (thermalH D β)) := by
  change Measurable ((fun z : Level × Level => coefficientH β (imageProfile D) z.1 z.2) ∘
    (fun z : Level × Level => (varianceMap D z.1,varianceMap D z.2)))
  exact (coefficientH_joint_measurable β hβ (imageProfile D)).comp (measurePair_clock (varianceMap D) hφ.measurable)

theorem thermalC_measurable : Measurable (fun z : (Level × Level) × Level => thermalC D β z.1.1 z.1.2 z.2) := by
  change Measurable ((fun z : Level × Level × Level => coefficientC β (imageProfile D) z.1 z.2.1 z.2.2) ∘
    (fun z : (Level × Level) × Level => (varianceMap D z.1.1,varianceMap D z.1.2,varianceMap D z.2)))
  exact (coefficientC_joint_measurable β hβ (imageProfile D)).comp (measureTriple_clock (varianceMap D) hφ.measurable)

theorem thermalE_measurable : Measurable (fun z : (Level × Level) × Level => thermalE D β z.1.1 z.1.2 z.2) := by
  change Measurable ((fun z : Level × Level × Level => coefficientE β (imageProfile D) z.1 z.2.1 z.2.2) ∘
    (fun z : (Level × Level) × Level => (varianceMap D z.1.1,varianceMap D z.1.2,varianceMap D z.2)))
  exact (coefficientE_joint_measurable β hβ (imageProfile D)).comp (measureTriple_clock (varianceMap D) hφ.measurable)

omit hβ hφ in
theorem thermalA_abs_le (p q : Level) : |thermalA D β p q| ≤ 1 := by
  unfold thermalA coefficientA
  apply (abs_integral_le_integral_abs.trans ?_)
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const (1:ℝ))
    (.of_forall fun ω => ?_)).trans_eq ?_
  · let m := scalarPathMagnetization β (imageProfile D)
    have h₁ : (m (varianceMap D p) ω)^2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (magField_bound β (imageProfile D) _ _) 2).trans_eq (one_pow _)
    have h₂ : (m (varianceMap D q) ω)^2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (magField_bound β (imageProfile D) _ _) 2).trans_eq (one_pow _)
    change |(m (varianceMap D p) ω)^2*(1-(m (varianceMap D q) ω)^2)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h₂))]
    exact (mul_le_mul h₁ (sub_le_self _ (sq_nonneg _)) (sub_nonneg.mpr h₂) zero_le_one).trans_eq (one_mul _)
  · rw [integral_const,probReal_univ,one_smul]

omit β hβ hφ in
theorem laterCovariance_abs_bound (p q : Level) : |laterCovariance D p q| ≤ 8 := by
  have hb (ω : Path.Point D) : ‖longitudinalResidual D p ω*planted D q ω‖ ≤ 8 := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul (directionBound D p p ω) (planted_abs_le D q ω)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h := norm_integral_le_of_norm_le_const (μ := Path.law D) (.of_forall hb)
  simpa only [laterCovariance,Real.norm_eq_abs,probReal_univ,mul_one] using h

theorem thermalB_abs_le {p q : Level} (hpq : p ≤ q) :
    |thermalB D β p q| ≤ signedTripleConstant β*(varianceMap D p:ℝ) :=
  coefficientB_abs_le β hβ (imageProfile D) (hφ hpq)

theorem thermalH_abs_le {p q : Level} (hpq : p ≤ q) :
    |thermalH D β p q| ≤ laterScalarConstant β*(varianceMap D p:ℝ) :=
  coefficientH_abs_le β hβ (imageProfile D) (hφ hpq)

theorem thermalC_abs_le {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    |thermalC D β p q u| ≤ signedTripleConstant β*(varianceMap D p:ℝ) :=
  coefficientC_abs_le β hβ (imageProfile D) (hφ hpq) (hφ hqu)

theorem thermalE_abs_le {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    |thermalE D β p q u| ≤ 2*signedTripleConstant β*(varianceMap D p:ℝ) :=
  coefficientE_abs_le β hβ (imageProfile D) (hφ hpq) (hφ hqu)

theorem thermalCommon_abs_le {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    |thermalC D β p q u+thermalE D β p q u| ≤ 4*β^2*((varianceMap D u:ℝ)-varianceMap D p) :=
  coefficientCommon_increment_le β hβ (imageProfile D) (hφ hpq) (hφ hqu)

omit hφ in
theorem thermalBalance (hφ' : StrictMono (varianceMap D)) {p q : Level} (hpq : p ≤ q) :
    thermalA D β p q-cdf D q*thermalB D β p q-
      (∫ u in Ioi q, thermalC D β p q u ∂freeMeasure D) = thermalH D β p q :=
  scalar_twoOrders_balance D hφ' β hβ hpq

end
end SKSharp.Thermal
