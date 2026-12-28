module
public import ShortThermalScalarStem
public import ShortThermalResponseIntegrability

@[expose] public section

open MeasureTheory Set Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

theorem scalarStem_old_covariance_sub (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    {p q : Level} (hpq : p ≤ q) :
    scalarThermalCovariance β hβ μ s (earlyArmTree false p q q) 0 1 4 5 -
      scalarThermalCovariance β hβ μ s (earlyArmTree false p q q) 3 1 4 5 =
      coefficientA β μ p q - coefficientB β μ p q := by
  rw [scalarStem_covariance_sub β hβ μ s false hpq le_rfl]
  simp only [Bool.false_eq_true,ite_false,pow_zero,mul_one]
  rw [scalarPathMagnetization_mixed β hβ.ne' μ hpq]
  let m := scalarPathMagnetization β μ
  have h₁ : Integrable (fun ω => (m p ω)^2) Paper.canonicalBrownianMeasure := by
    simpa only [pow_zero,mul_one] using integrable_scalarPathPowers β hβ.ne' μ p q q 2 0 0
  have h₂ : Integrable (fun ω => m p ω*(m q ω)^3) Paper.canonicalBrownianMeasure := by
    simpa only [pow_zero,pow_one,mul_one] using integrable_scalarPathPowers β hβ.ne' μ p q q 1 3 0
  have h₃ : Integrable (fun ω => (m p ω)^2*(m q ω)^2) Paper.canonicalBrownianMeasure := by
    simpa only [pow_zero,mul_one] using integrable_scalarPathPowers β hβ.ne' μ p q q 2 2 0
  unfold coefficientA coefficientB
  simp only [mul_sub,mul_one]
  rw [integral_sub h₁ h₃,integral_sub h₂ h₃,sub_sub_sub_cancel_right]

theorem scalarStem_fresh_covariance_sub (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    scalarThermalCovariance β hβ μ s (earlyArmTree true p q u) 0 1 4 5 -
      scalarThermalCovariance β hβ μ s (earlyArmTree true p q u) 3 1 4 5 =
      coefficientE β μ p q u := by
  rw [scalarStem_covariance_sub β hβ μ s true hpq hqu]
  simp only [ite_true]
  let m := scalarPathMagnetization β μ
  have h₁ : Integrable (fun ω => m p ω*m q ω*(m u ω)^2) Paper.canonicalBrownianMeasure := by
    simpa only [pow_one] using integrable_scalarPathPowers β hβ.ne' μ p q u 1 1 2
  have h₂ : Integrable (fun ω => m p ω*(m q ω)^3) Paper.canonicalBrownianMeasure := by
    simpa only [pow_zero,pow_one,mul_one] using integrable_scalarPathPowers β hβ.ne' μ p q q 1 3 0
  have h₃ : Integrable (fun ω => (m p ω)^2*(m q ω)^2) Paper.canonicalBrownianMeasure := by
    simpa only [pow_zero,mul_one] using integrable_scalarPathPowers β hβ.ne' μ p q q 2 2 0
  rw [coefficientE,coefficientC_eq_moment β hβ.ne' μ hpq hqu,coefficientB,integral_sub h₁ h₃,
    integral_sub h₂ h₃,sub_sub_sub_cancel_right]

theorem thermalOldStem_balance (D : Trial) (β : ℝ) (hβ : β ≠ 0)
    (hφ : StrictMono (varianceMap D)) {p q : Level} (hpq : p ≤ q) :
    thermalA D β p q - thermalB D β p q -
      (∫ u in Ioi q, thermalE D β p q u ∂freeMeasure D) = thermalH D β p q := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hE : ∀ u, thermalE D β p q u = thermalC D β p q u - thermalB D β p q := fun _ => rfl
  simp_rw [hE]
  rw [integral_sub (thermalC_integrableOn D β hβ hφ.monotone hpq) (integrable_const _),
    setIntegral_const,smul_eq_mul,freeMeasure_tailMass]
  have he := thermalBalance D β hβ hφ hpq
  linarith only [he,show (1-cdf D q)*thermalB D β p q =
    thermalB D β p q - cdf D q*thermalB D β p q by ring]

theorem earlierResponse_signedStem (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (β : ℝ) (hβ : β ≠ 0) (hφ : StrictMono (varianceMap D)) {p q : Level} (hpq : p ≤ q) :
    -(thermalA D β p q-thermalB D β p q)*residualCovariance D p q q +
      (∫ u in Ioi q, thermalE D β p q u*(residualCovariance D p q q-residualCovariance D p q u) ∂freeMeasure D) =
      thermalEarlierPair D β p q := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hE : IntegrableOn (thermalE D β p q) (Ioi q) (freeMeasure D) :=
    (thermalC_integrableOn D β hβ hφ.monotone hpq).sub (integrable_const _)
  have hER := thermalE_residual_integrableOn D β hN ht hβ hφ.monotone hpq
  simp_rw [mul_sub]
  rw [integral_sub (hE.mul_const _) hER,integral_mul_const,thermalEarlierPair,earlierResponse]
  rw [← thermalOldStem_balance D β hβ hφ hpq]
  ring

end
end SKSharp.Thermal
