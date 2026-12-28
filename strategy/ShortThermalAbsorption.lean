module
public import ShortThermalRows

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper
open scoped ENNReal

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 600000

theorem squareRootAbsorption {I E L δ ε : ℝ} (hI : 0 ≤ I) (hδ : 0 < δ)
    (hε : ε ≤ δ/2) (h : δ*I ≤ E + L*√I + ε*I) :
    I ≤ 4*(E/δ + (L/δ)^2) := by
  let a := E/δ
  let b := L/δ
  have hhalf : δ*I ≤ 2*(E + L*√I) := by
    linarith only [h, mul_le_mul_of_nonneg_right hε hI]
  have hPrice : I ≤ 2*a + 2*b*√I := by
    apply (mul_le_mul_iff_right₀ hδ).mp
    refine hhalf.trans_eq ?_
    unfold a b
    field_simp
  have ht := sq_nonneg (√I-2*b)
  nlinarith only [hPrice, ht, Real.sq_sqrt hI]

theorem weightedGap (D : Trial) {ν : Measure Level} [IsFiniteMeasure ν]
    {v δ : ℝ} (hv : 0 < v) (hδ : 0 ≤ δ)
    {g : Level → ℝ} (hGap : ∀ p ∈ cutoffBand v, δ*(p : ℝ)^2 ≤ g p)
    (hInt : IntegrableOn (fun p : Level => weight v p * g p * longitudinal D p) (cutoffBand v) ν) :
    δ * cutoffEnergy D ν v ≤
      ∫ p in cutoffBand v, weight v p * g p * longitudinal D p ∂ν := by
  rw [cutoffEnergy_eq_band D ν hv, ← integral_const_mul]
  refine setIntegral_mono_of_nonneg (fun _ _ => mul_nonneg hδ (sq_nonneg _)) ?_ hInt
  intro p hp
  have hP : 0 < (p : ℝ) := hv.trans_le hp
  have hj : 0 ≤ longitudinal D p := native_longitudinal_nonneg D p
  change δ * (taper v p * √(longitudinal D p))^2 ≤ _
  rw [mul_pow, Real.sq_sqrt hj]
  have hθ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hGap p hp) (show 0 ≤ weight v p by unfold weight; positivity)) hj
  refine (le_of_eq ?_).trans hθ
  unfold weight
  rw [max_eq_left (show v ≤ (p : ℝ) from hp)]
  field_simp [hP.ne']

theorem cutoffEnergy_le_of_weightedResponse (D : Trial) {ν : Measure Level} [IsFiniteMeasure ν]
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {v C A G : ℝ}
    (hv : 0 < v) (hv1 : v ≤ 1) (hC : 0 ≤ C)
    (hν : CutoffMassBound ν v C) (hA : 0 < A) (hG : 0 ≤ G)
    (hMean : ∀ p : Level, expectedSelfOverlap D p ≤ G*max (p : ℝ) v)
    (hCDF : ∀ z ∈ Icc (v/2) 1, A*z ≤ cdf D z)
    {δ ε E L K diag diff common : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hK : 0 ≤ K) (hd : 0 ≤ diag) (hw : 0 ≤ diff) (hc : 0 ≤ common)
    (hSlack : ε*(diag*C+common*C^2)/v^2 ≤ δ/2)
    {Y : Level → ℝ} (hY0 : ∀ p ∈ cutoffBand v, 0 ≤ Y p)
    (hY : ∀ p ∈ cutoffBand v, Y p ≤ K * max (p : ℝ) v * √(longitudinal D p))
    (hResponse :
      δ*cutoffEnergy D ν v ≤ E + L*√(cutoffEnergy D ν v) +
      (∫ p in cutoffBand v, weight v p * Y p ∂ν) +
      diag * ((∫ p in cutoffBand v, ∫ u in Ioi p, weight v p * ((u : ℝ)-p) *
        residualVariance D p u ∂ν ∂ν) +
        ε * ∫ p in cutoffBand v, ∫ u in Ioi p, weight v p * residualVariance D p u ∂ν ∂ν) +
      diff * (∫ q in cutoffBand v, ∫ p in Iio q, |weight v p - weight v q| *
        max (p : ℝ) v *
        (|residualCovariance D p q q| + ∫ u in Ioi q, |residualCovariance D p q u| ∂ν) ∂ν ∂ν) +
      common * ((∫ q in cutoffBand v, ∫ u in Ioi q, ∫ p in Iio q,
        weight v p * ((u : ℝ)-p) * |residualCovariance D p q u| ∂ν ∂ν ∂ν) +
        ε * ∫ q in cutoffBand v, ∫ u in Ioi q, ∫ p in Iio q,
          weight v p * |residualCovariance D p q u| ∂ν ∂ν ∂ν)) :
    let R := resolutionPrice D A G
    let E₀ := E + diag*(4*C^2*R/v)
    let L₀ := L + (K+diff*(4*C*(1+C)*√R))*√(2*C/v) + common*(6*C^2*√R/√v)*√C
    cutoffEnergy D ν v ≤ 4*(E₀/δ+(L₀/δ)^2) := by
  intro R E₀ L₀
  have hI : 0 ≤ cutoffEnergy D ν v := integral_nonneg fun _ => sq_nonneg _
  have hLater := integratedLaterEnvelope D hN ht hv hv1 hC hν hK Y hY0 hY
  have hDiag := integratedDiagonalFuture D hN ht hv hv1 hC hν hA hG hMean hCDF
  have hDiagε := integratedDiagonalMissing D hN ht hv hv1 hν
  have hDiff := integratedDifferenceKernel D hN ht hv hv1 hC hν hA hG hMean hCDF
  have hCommon := integratedCommonKernel D hN ht hv hv1 hC hν hA hG hMean hCDF
  have hCommonε := integratedCommonMissing D hN ht hv hv1 hC hν
  have he : E+L*√(cutoffEnergy D ν v) ≤ E+L*√(cutoffEnergy D ν v) := le_rfl
  have hh := add_le_add (add_le_add (add_le_add he hLater)
    (mul_le_mul_of_nonneg_left (add_le_add hDiag (mul_le_mul_of_nonneg_left hDiagε hε)) hd))
    (mul_le_mul_of_nonneg_left hDiff hw)
  have hi := add_le_add hh (mul_le_mul_of_nonneg_left
    (add_le_add hCommon (mul_le_mul_of_nonneg_left hCommonε hε)) hc)
  apply squareRootAbsorption hI hδ hSlack
  refine (hResponse.trans hi).trans_eq ?_
  unfold E₀ L₀ R
  ring

end
end SKSharp.Thermal
