module
public import ShortThermalTail
public import ShortThermalF2
public import QuantitativePaper.VectorCovarianceTraceMeasurability

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

theorem traceChain (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    0 ≤ meanHessianCovariance D q ∧ 0 ≤ meanCovarianceSquare D q ∧
    meanHessianCovariance D q ≤ scoreEnergy D q ∧
    meanCovarianceSquare D q ≤ meanHessianSquare D q / cdf D q^2 := by
  let H := fun z : Sample D => spinHessian D q z.1
  let C := fun z : Sample D => spinCovariance D q z.1
  let c := cdf D q
  have hc : 0 < c := cdf_positive D q
  have hpt : ∀ᵐ z ∂physicalLaw D,
      0 ≤ Matrix.trace (H z * C z) ∧ 0 ≤ Matrix.trace (C z * C z) ∧
      c * Matrix.trace (H z * C z) ≤ Matrix.trace (H z * H z) ∧
      c^2 * Matrix.trace (C z * C z) ≤ Matrix.trace (H z * H z) := by
    filter_upwards [(native.spin.2.1 D hN ht).2.2.2] with z hz
    obtain ⟨hC,hHC,_,_⟩ := hz q
    have hH : (H z).PosSemidef := by
      have he := hHC.add (hC.smul hc.le)
      rwa [sub_add_cancel] at he
    have ha := matrix_trace_mul_nonneg (H z) (H z - c • C z) hH hHC
    have hb := matrix_trace_mul_nonneg (H z - c • C z) (C z) hHC hC
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at ha
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hb
    exact ⟨matrix_trace_mul_nonneg _ _ hH hC, matrix_trace_mul_nonneg _ _ hC hC,
      by linarith only [ha], by nlinarith only [ha, mul_nonneg hc.le hb]⟩
  have hI : Integrable (fun z => Matrix.trace (H z * H z)) (physicalLaw D) := by
    have hm := measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N)
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
    have hi : Integrable (fun z : VectorDisorderBrownianSample D.N =>
        Matrix.trace (spinHessian D q z * spinHessian D q z))
        (vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) := by
      simp_rw [spinHessian, vectorMeasureHessianMatrix_trace_square]
      exact integrable_vectorMeasureHessianEnergy D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    exact hm.integrable_comp_of_integrable hi
  refine ⟨div_nonneg (integral_nonneg_of_ae (hpt.mono fun _ h => h.1)) (sq_nonneg _),
    div_nonneg (integral_nonneg_of_ae (hpt.mono fun _ h => h.2.1)) (sq_nonneg _), ?_, ?_⟩
  · have h : (∫ z, Matrix.trace (H z * C z) ∂physicalLaw D) ≤
        ∫ z, Matrix.trace (H z * H z) / c ∂physicalLaw D := by
      apply integral_mono_of_nonneg (hpt.mono fun _ h => h.1) (hI.div_const c)
      exact hpt.mono fun _ h => (le_div_iff₀ hc).mpr (by linarith only [h.2.2.1])
    unfold meanHessianCovariance scoreEnergy meanHessianSquare
    rw [integral_div] at h
    exact (div_le_div_of_nonneg_right h (sq_nonneg (D.N : ℝ))).trans_eq (by
      change _ = (∫ z, Matrix.trace (H z * H z) ∂physicalLaw D)/(D.N : ℝ)^2/c
      ring)
  · have h : (∫ z, Matrix.trace (C z * C z) ∂physicalLaw D) ≤
        ∫ z, Matrix.trace (H z * H z) / c^2 ∂physicalLaw D := by
      apply integral_mono_of_nonneg (hpt.mono fun _ h => h.2.1) (hI.div_const (c^2))
      exact hpt.mono fun _ h => (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by linarith only [h.2.2.2])
    unfold meanCovarianceSquare meanHessianSquare
    rw [integral_div] at h
    exact (div_le_div_of_nonneg_right h (sq_nonneg (D.N : ℝ))).trans_eq (by
      change _ = (∫ z, Matrix.trace (H z * H z) ∂physicalLaw D)/(D.N : ℝ)^2/c^2
      ring)

theorem covariance_ae_eq_native (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    ∀ᵐ z ∂physicalLaw D, spinCovariance D q z.1 =
      vectorMeasureSpinCovariance D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q z.1 := by
  obtain ⟨hpast, hmom⟩ := native.spin.1 D hN ht
  have hentries : ∀ᵐ z ∂physicalLaw D, ∀ i j : Fin D.N, spinCovariance D q z.1 i j =
      vectorMeasureSpinCovariance D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q z.1 i j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    have hrestart := (hmom q i j).2.1
    dsimp only at hrestart
    rw [hpast q] at hrestart
    have hnative := vectorMeasureSpinPathLaw_terminal_observable_condExp
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
      (fun σ : Configuration D.N => Paper.spinSign (σ i) * Paper.spinSign (σ j))
    filter_upwards [hrestart.symm.trans hnative] with z hz
    unfold vectorMeasureSpinCovariance
    exact eq_sub_iff_add_eq.mpr hz
  filter_upwards [hentries] with z hz
  exact funext fun i => funext fun j => hz i j

theorem meanCovarianceSquare_measurable (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Measurable (meanCovarianceSquare D) := by
  let cov := vectorMeasureSpinCovariance (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let trace (q : Level) (x : VectorDisorderBrownianSample D.N) := (cov q x * cov q x).trace
  have htrace (q : Level) : Measurable (trace q) := by
    simp only [trace, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (measurable_vectorMeasureSpinCovariance_entry
        D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q i j).mul
      (measurable_vectorMeasureSpinCovariance_entry
        D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q j i)
  have heq : meanCovarianceSquare D = fun q =>
      (∫ x, trace q x ∂vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) /
        (D.N : ℝ)^2 := by
    funext q
    unfold meanCovarianceSquare
    congr 1
    rw [← integral_vectorMeasureSpinPathLaw_sample
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) (trace q) (htrace q)]
    apply integral_congr_ae
    filter_upwards [covariance_ae_eq_native D hN ht q] with z hz
    simp only [trace, cov, hz]
  rw [heq]
  exact (measurable_integral_vectorMeasureSpinCovariance_trace_square (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).div_const _

theorem meanCovarianceSquare_integrable {ν : Measure Level} [IsFiniteMeasure ν]
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Integrable (meanCovarianceSquare D) ν := by
  have hH := (native.spin.2.2.1 D hN ht).1
  rcases (isCompact_range hH).bddAbove with ⟨K,hK⟩
  refine Integrable.of_bound (meanCovarianceSquare_measurable D hN ht).aestronglyMeasurable
    (K/D.s^2) (.of_forall fun q => ?_)
  have h := traceChain D hN ht q
  rw [Real.norm_of_nonneg h.2.1]
  have hnon : 0 ≤ meanHessianSquare D q := by
    rw [meanHessianSquare_eq]
    exact div_nonneg (integral_nonneg fun z =>
      (vectorMeasureHessianEnergy_nonneg_le _ _ _ _ _ z).1) (sq_nonneg _)
  have hf := parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property q
  have hk := hK (mem_range_self q)
  exact h.2.2.2.trans (div_le_div₀ (hnon.trans hk) hk (sq_pos_of_pos D.floorRange.1)
    (pow_le_pow_left₀ D.floorRange.1.le hf 2))

private instance : IsFiniteMeasure (freeMeasure D) :=
  parisiFreeMeasure_finite D.profile.val D.s

theorem meanHessianSquare_nonneg (q : Level) : 0 ≤ meanHessianSquare D q := by
  rw [meanHessianSquare_eq]
  exact div_nonneg (integral_nonneg fun z =>
    (vectorMeasureHessianEnergy_nonneg_le _ _ _ _ _ z).1) (sq_nonneg _)

theorem meanHessianSquare_integrable (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Integrable (meanHessianSquare D) (freeMeasure D) := by
  have hH := (native.spin.2.2.1 D hN ht).1
  obtain ⟨K,hK⟩ := (isCompact_range hH).bddAbove
  exact Integrable.of_bound hH.measurable.aestronglyMeasurable K (.of_forall fun q => by
    rw [Real.norm_of_nonneg (meanHessianSquare_nonneg D q)]
    exact hK (mem_range_self q))

theorem bandScoreEnergy_of_integratedTrace (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {v A T : ℝ}
    (hv : 0 < v) (hA : 0 < A)
    (hCDF : ∀ q ∈ cutoffBand v, A * (q : ℝ) ≤ cdf D q)
    (hTrace : (∫ q, meanHessianSquare D q ∂freeMeasure D) ≤ T) :
    bandScoreEnergy D v ≤ T/(A*v) := by
  let f := meanHessianSquare D
  have hfi := meanHessianSquare_integrable D hN ht
  calc
    _ ≤ ∫ q in cutoffBand v, f q/(A*v) ∂freeMeasure D := by
      apply setIntegral_mono_of_nonneg (fun q _ => scoreEnergy_nonneg D q) _
        (hfi.div_const _).integrableOn
      intro q hq
      change f q / cdf D q ≤ f q / (A*v)
      exact div_le_div_of_nonneg_left (meanHessianSquare_nonneg D q) (mul_pos hA hv)
        ((mul_le_mul_of_nonneg_left hq hA.le).trans (hCDF q hq))
    _ = (∫ q in cutoffBand v, f q ∂freeMeasure D)/(A*v) := integral_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right
      ((setIntegral_le_integral hfi (.of_forall (meanHessianSquare_nonneg D))).trans hTrace)
      (mul_nonneg hA.le hv.le)

theorem bandTransverse_of_integratedTrace (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {v A T : ℝ}
    (hv : 0 < v) (hA : 0 < A)
    (hCDF : ∀ q ∈ cutoffBand v, A * (q : ℝ) ≤ cdf D q)
    (hTrace : (∫ q, meanHessianSquare D q ∂freeMeasure D) ≤ T) :
    (∫ q in cutoffBand v, meanCovarianceSquare D q ∂freeMeasure D) ≤ T/(A*v)^2 := by
  let f := meanHessianSquare D
  have hfi := meanHessianSquare_integrable D hN ht
  calc
    _ ≤ ∫ q in cutoffBand v, f q/(A*v)^2 ∂freeMeasure D := by
      apply setIntegral_mono_of_nonneg (fun q _ => (traceChain D hN ht q).2.1) _
        (hfi.div_const _).integrableOn
      intro q hq
      refine (traceChain D hN ht q).2.2.2.trans ?_
      exact div_le_div_of_nonneg_left (meanHessianSquare_nonneg D q) (sq_pos_of_pos (mul_pos hA hv))
        (pow_le_pow_left₀ (mul_nonneg hA.le hv.le)
          ((mul_le_mul_of_nonneg_left hq hA.le).trans (hCDF q hq)) 2)
    _ = (∫ q in cutoffBand v, f q ∂freeMeasure D)/(A*v)^2 := integral_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right
      ((setIntegral_le_integral hfi (.of_forall (meanHessianSquare_nonneg D))).trans hTrace)
      (sq_nonneg _)

theorem bandScoreEnergy_of_slope (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v A C T : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hA : 0 < A) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hν : CutoffMassBound (freeMeasure D) v C)
    (hCDF : ∀ q ∈ cutoffBand v, A * (q : ℝ) ≤ cdf D q)
    (hTrace : ∀ᵐ q ∂(freeMeasure D).restrict (cutoffBand v), meanHessianSquare D q ≤ T) :
    bandScoreEnergy D v ≤ T/A * C * (1+Real.log (1/v)) := by
  have hi : IntegrableOn (fun q : Level => T/A * (q : ℝ)⁻¹) (cutoffBand v) (freeMeasure D) := by
    apply (((cutoffInvMemLp (ν := freeMeasure D) hv 1).integrable le_rfl).const_mul (T/A)).integrableOn.congr_fun _
      (cutoffBand_measurable _)
    intro q hq
    simp only [max_eq_left (show v ≤ (q : ℝ) from hq)]
  calc
    _ ≤ ∫ q in cutoffBand v, T/A * (q : ℝ)⁻¹ ∂freeMeasure D := by
      apply integral_mono_ae (scoreEnergy_integrable D hN ht).integrableOn hi
      filter_upwards [hTrace, ae_restrict_mem (cutoffBand_measurable v)] with q hq hband
      have hq0 : 0 < (q : ℝ) := hv.trans_le hband
      change meanHessianSquare D q / cdf D q ≤ _
      calc
        _ ≤ T / (A*(q : ℝ)) := div_le_div₀ hT hq (mul_pos hA hq0) (hCDF q hband)
        _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = T/A * (∫ q in cutoffBand v, (q : ℝ)⁻¹ ∂freeMeasure D) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left (cutoffBand_inv hv hv1 hC hν)
      (div_nonneg hT hA.le)).trans_eq (mul_assoc _ _ _).symm

theorem bandTransverse_of_slope (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v A C T : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hA : 0 < A) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hν : CutoffMassBound (freeMeasure D) v C)
    (hCDF : ∀ q ∈ cutoffBand v, A * (q : ℝ) ≤ cdf D q)
    (hTrace : ∀ᵐ q ∂(freeMeasure D).restrict (cutoffBand v), meanHessianSquare D q ≤ T) :
    (∫ q in cutoffBand v, meanCovarianceSquare D q ∂freeMeasure D) ≤ T/A^2 * (2*C/v) := by
  have hi : IntegrableOn (fun q : Level => T/A^2 * ((q : ℝ)^2)⁻¹)
      (cutoffBand v) (freeMeasure D) := by
    apply (((cutoffInvSquareMemLp (ν := freeMeasure D) hv 1).integrable le_rfl).const_mul (T/A^2)).integrableOn.congr_fun _
      (cutoffBand_measurable _)
    intro q hq
    simp only [max_eq_left (show v ≤ (q : ℝ) from hq)]
  calc
    _ ≤ ∫ q in cutoffBand v, T/A^2 * ((q : ℝ)^2)⁻¹ ∂freeMeasure D := by
      apply integral_mono_ae (meanCovarianceSquare_integrable D hN ht).integrableOn hi
      filter_upwards [hTrace, ae_restrict_mem (cutoffBand_measurable v)] with q hq hband
      have hq0 : 0 < (q : ℝ) := hv.trans_le hband
      calc
        _ ≤ meanHessianSquare D q/(cdf D q)^2 := (traceChain D hN ht q).2.2.2
        _ ≤ T/(A*(q : ℝ))^2 := div_le_div₀ hT hq (sq_pos_of_pos (mul_pos hA hq0))
          (pow_le_pow_left₀ (mul_nonneg hA.le hq0.le) (hCDF q hband) 2)
        _ = _ := by simp only [div_eq_mul_inv, mul_pow, mul_inv_rev]; ring
    _ = T/A^2 * (∫ q in cutoffBand v, ((q : ℝ)^2)⁻¹ ∂freeMeasure D) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (cutoffBand_invSquare hv hv1 hC hν) (by positivity)

end
end SKSharp.Thermal
