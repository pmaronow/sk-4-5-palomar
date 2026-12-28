module
public import ShortThermalResponseIntegrability

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial) (β : ℝ)

theorem signedTripleConstant_nonneg : 0 ≤ signedTripleConstant β := by
  unfold signedTripleConstant scalarFieldSquareConstant
  positivity

theorem laterScalarConstant_nonneg : 0 ≤ laterScalarConstant β := by
  unfold laterScalarConstant scalarFieldSquareConstant
  positivity

set_option maxHeartbeats 900000 in
theorem thermalLaterPair_abs_le (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) {p q : Level} (hpq : p ≤ q) :
    |thermalLaterPair D β p q| ≤ 12+32*signedTripleConstant β := by
  let K := signedTripleConstant β
  have hK : 0 ≤ K := signedTripleConstant_nonneg β
  let a := cdf D q
  let A := thermalA D β p q
  let B := thermalB D β p q
  let C := thermalC D β p q
  let Y := laterCovariance D p q
  let L := residualCovariance D p q q
  let L' := residualCovariance D p q
  have ha : 0 ≤ a := Paper.parisiCDF_nonneg _ _
  have ha' : a ≤ 1 := Paper.parisiCDF_le_one _ _
  have hbY : |Y| ≤ 8 := laterCovariance_abs_bound D p q
  have hbL : |L| ≤ 4 := residualCovariance_abs_bound D p q q
  have hL₁ : |Y-L| ≤ 12 := (abs_sub _ _).trans (by linarith only [hbY,hbL])
  have hL₂ : |Y-2*L| ≤ 16 := (abs_sub _ _).trans (by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [hbY,hbL])
  have hA : |A| ≤ 1 := thermalA_abs_le D β p q
  have hB : |B| ≤ K := (thermalB_abs_le D β hβ hφ hpq).trans
    (mul_le_of_le_one_right hK (varianceMap D p).property.2)
  have hC (u : Level) (hqu : q ≤ u) : |C u| ≤ K := (thermalC_abs_le D β hβ hφ hpq hqu).trans
    (mul_le_of_le_one_right hK (varianceMap D p).property.2)
  have h₁ : |(-A)*(Y-L)| ≤ 12 := by
    rw [abs_mul,abs_neg]
    exact (mul_le_mul hA hL₁ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₂ : |a/2*B*(Y-2*L)| ≤ 8*K := by
    rw [abs_mul,abs_mul,abs_of_nonneg (div_nonneg ha (by norm_num))]
    calc
      _ ≤ ((1/2)*K)*16 := mul_le_mul (mul_le_mul (by linarith only [ha']) hB (abs_nonneg _) (by norm_num))
        hL₂ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h₃ : |∫ u in Ioi q, C u*(Y-2*L+(L-L' u)) ∂freeMeasure D| ≤ 24*K := by
    apply freeTail_abs_le D q (by positivity)
    intro u hu
    have hL' : |L' u| ≤ 4 := residualCovariance_abs_bound D p q u
    have hsum : |Y-2*L+(L-L' u)| ≤ 24 := ((abs_add_le _ _).trans (add_le_add hL₂ (abs_sub _ _))).trans
      (by linarith only [hbL,hL'])
    rw [abs_mul]
    exact (mul_le_mul (hC u hu.le) hsum (abs_nonneg _) hK).trans_eq (mul_comm ..)
  unfold thermalLaterPair
  rw [laterResponse_eq_algebraic D hN ht _ _ _ _ _ hpq]
  change |(-A)*(Y-L)+a/2*B*(Y-2*L)+(∫ u in Ioi q, C u*(Y-2*L+(L-L' u)) ∂freeMeasure D)| ≤ _
  have hh := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  exact hh.trans_eq (by unfold K; ring)

theorem thermalEarlierPair_abs_le (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) {p q : Level} (hpq : p ≤ q) :
    |thermalEarlierPair D β p q| ≤ 4*laterScalarConstant β+8*signedTripleConstant β := by
  have hK := signedTripleConstant_nonneg β
  have hH := laterScalarConstant_nonneg β
  have hH' := (thermalH_abs_le D β hβ hφ hpq).trans
    (mul_le_of_le_one_right hH (varianceMap D p).property.2)
  have hE' (u : Level) (hu : q ≤ u) := (thermalE_abs_le D β hβ hφ hpq hu).trans
    (mul_le_of_le_one_right (mul_nonneg (by norm_num) hK) (varianceMap D p).property.2)
  have h₁ : |-(thermalH D β p q)*residualCovariance D p q q| ≤ 4*laterScalarConstant β := by
    rw [abs_mul,abs_neg]
    exact (mul_le_mul hH' (residualCovariance_abs_bound D p q q) (abs_nonneg _) hH).trans_eq (mul_comm ..)
  have h₂ : |∫ u in Ioi q, thermalE D β p q u*residualCovariance D p q u ∂freeMeasure D| ≤
      8*signedTripleConstant β := by
    apply freeTail_abs_le D q (by positivity)
    intro u hu
    rw [abs_mul]
    exact (mul_le_mul (hE' u hu.le) (residualCovariance_abs_bound D p q u)
      (abs_nonneg _) (mul_nonneg (by norm_num) hK)).trans_eq (by ring)
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

set_option maxHeartbeats 750000 in
theorem nativeWeightedTwoOrders_actual
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hβ : β ≠ 0) (hφ : StrictMono (varianceMap D))
    {v : ℝ} (hv : 0 < v) :
    let ν := freeMeasure D
    (∫ p in cutoffBand v, weight v p * (∫ q in Ioi p, thermalLaterPair D β p q ∂ν) ∂ν) +
      (∫ q in cutoffBand v, weight v q * (∫ p in Iio q, thermalEarlierPair D β p q ∂ν) ∂ν) =
      ∫ q in cutoffBand v, ∫ p in Iio q,
        weight v p * (laterScalarWeight D β p q*laterCovariance D p q)+
          (weight v p-weight v q)*(thermalH D β p q*residualCovariance D p q q+
            ∫ u in Ioi q, thermalE D β p q u*residualCovariance D p q u ∂ν)-
          weight v p*(∫ u in Ioi q, (thermalC D β p q u+thermalE D β p q u)*residualCovariance D p q u ∂ν)
        ∂ν ∂ν := by
  intro ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hmE : Measurable (responseTriangle.indicator
      (fun z => weight v z.2 * thermalEarlierPair D β z.1 z.2)) :=
    (((thermalWeight_continuous hv).measurable.comp measurable_snd).mul
      (thermalEarlierPair_measurable D β hN ht hβ hφ.monotone)).indicator responseTriangle_measurable
  have hK := signedTripleConstant_nonneg β
  have hH := laterScalarConstant_nonneg β
  have hL : Integrable (responseTriangle.indicator (fun z => weight v z.1 * thermalLaterPair D β z.1 z.2))
      (ν.prod ν) := by
    refine triangular_integrable_of_bounded (K := (1/v^2)*(12+32*signedTripleConstant β)) (by positivity)
      (thermalLaterPair_triangle D β hN ht hβ hφ.monotone hv) ?_
    intro z hz
    rw [abs_mul,abs_of_nonneg (thermalWeight_bound hv z.1).1]
    exact mul_le_mul (thermalWeight_bound hv z.1).2 (thermalLaterPair_abs_le D β hN ht hβ hφ.monotone hz.le)
      (abs_nonneg _) (by positivity)
  have hE : Integrable (responseTriangle.indicator (fun z => weight v z.2 * thermalEarlierPair D β z.1 z.2))
      (ν.prod ν) := by
    refine triangular_integrable_of_bounded (K := (1/v^2)*(4*laterScalarConstant β+8*signedTripleConstant β))
      (by positivity) hmE ?_
    intro z hz
    rw [abs_mul,abs_of_nonneg (thermalWeight_bound hv z.2).1]
    exact mul_le_mul (thermalWeight_bound hv z.2).2 (thermalEarlierPair_abs_le D β hβ hφ.monotone hz.le)
      (abs_nonneg _) (by positivity)
  exact nativeWeightedTwoOrders D hN ht hv (fun q => cdf D q) (thermalA D β) (thermalB D β)
    (thermalH D β) (thermalC D β) (thermalE D β)
    (fun _ _ h => thermalC_integrableOn D β hβ hφ.monotone h.le)
    (fun _ _ h => thermalC_residual_integrableOn D β hN ht hβ hφ.monotone h.le)
    (fun _ _ h => thermalE_residual_integrableOn D β hN ht hβ hφ.monotone h.le)
    (fun _ _ h => thermalBalance D β hβ hφ h.le) hL hE

end
end SKSharp.Thermal
