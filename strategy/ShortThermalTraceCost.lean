module
public import ShortThermalTrace

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.Thermal
noncomputable section

private instance (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  parisiFreeMeasure_finite D.profile.val D.s

theorem scalarWeightedTrace_pointwise (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v A G φ : ℝ} {p : Level} (hv : 0 < v) (hp : v ≤ (p : ℝ))
    (hA : 0 < A) (hφ : 0 ≤ φ) (hφ' : φ ≤ G*(p : ℝ))
    (hCDF : A*(p : ℝ) ≤ cdf D p) :
    weight v p * φ * meanHessianCovariance D p ≤
      (G/A)*((p : ℝ)^2)⁻¹*meanHessianSquare D p := by
  have hp0 : 0 < (p : ℝ) := hv.trans_le hp
  have hθ := taperBounds hv (le_refl (p:ℝ))
  have hW : weight v p ≤ ((p : ℝ)^2)⁻¹ := by
    unfold weight
    rw [max_eq_left hp]
    refine (div_le_div_of_nonneg_right ?_ (sq_nonneg _)).trans_eq (one_div _)
    simpa only [one_pow] using pow_le_pow_left₀ hθ.1 hθ.2.2 2
  have hCov := traceChain D hN ht p
  have hφprice : φ * meanHessianCovariance D p ≤ (G/A)*meanHessianSquare D p := by
    have hH := meanHessianSquare_nonneg D p
    calc
      _ ≤ φ*scoreEnergy D p := mul_le_mul_of_nonneg_left hCov.2.2.1 hφ
      _ ≤ φ * (meanHessianSquare D p/(A*(p : ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hH (mul_pos hA hp0) hCDF) hφ
      _ ≤ (G*(p : ℝ)) * (meanHessianSquare D p/(A*(p : ℝ))) :=
        mul_le_mul_of_nonneg_right hφ' (div_nonneg hH (mul_nonneg hA.le hp0.le))
      _ = _ := by field_simp [hp0.ne', hA.ne']
  rw [mul_assoc]
  exact (mul_le_mul hW hφprice (mul_nonneg hφ hCov.1) (inv_nonneg.mpr (sq_nonneg _)))
    |>.trans_eq (by ring)

theorem weightedTrace_of_integratedSlope (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v A G T : ℝ} (hv : 0 < v) (hA : 0 < A) (hG : 0 ≤ G)
    (hCDF : ∀ p ∈ cutoffBand v, A*(p : ℝ) ≤ cdf D p)
    {φ : Level → ℝ} (hφ : ∀ p ∈ cutoffBand v, 0 ≤ φ p ∧ φ p ≤ G*(p : ℝ))
    (hT : (∫ p, meanHessianSquare D p ∂freeMeasure D) ≤ T) :
    (∫ p in cutoffBand v, weight v p*φ p*meanHessianCovariance D p ∂freeMeasure D) ≤
      G/A * (v^2)⁻¹ * T := by
  let B := G/A*(v^2)⁻¹
  have hB : 0 ≤ B := by positivity
  have hI := meanHessianSquare_integrable D hN ht
  calc
    _ ≤ ∫ p in cutoffBand v, B*meanHessianSquare D p ∂freeMeasure D := by
      apply setIntegral_mono_of_nonneg _ _ (hI.const_mul B).integrableOn
      · exact fun p hp => mul_nonneg (mul_nonneg (by unfold weight; positivity) (hφ p hp).1)
          (traceChain D hN ht p).1
      · intro p hp
        refine (scalarWeightedTrace_pointwise D hN ht hv hp hA (hφ p hp).1
          (hφ p hp).2 (hCDF p hp)).trans ?_
        unfold B
        have h := inv_anti₀ (sq_pos_of_pos hv) (pow_le_pow_left₀ hv.le hp 2)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (div_nonneg hG hA.le))
          (meanHessianSquare_nonneg D p)
    _ = B * (∫ p in cutoffBand v, meanHessianSquare D p ∂freeMeasure D) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral hI (.of_forall (meanHessianSquare_nonneg D))).trans hT) hB

theorem weightedTrace_of_pointwiseSlope (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v A G C T : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hA : 0 < A) (hG : 0 ≤ G)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hm : CutoffMassBound (freeMeasure D) v C)
    (hCDF : ∀ p ∈ cutoffBand v, A*(p : ℝ) ≤ cdf D p)
    {φ : Level → ℝ} (hφ : ∀ p ∈ cutoffBand v, 0 ≤ φ p ∧ φ p ≤ G*(p : ℝ))
    (hSlope : ∀ᵐ p ∂(freeMeasure D).restrict (cutoffBand v), meanHessianSquare D p ≤ T) :
    (∫ p in cutoffBand v, weight v p*φ p*meanHessianCovariance D p ∂freeMeasure D) ≤
      G/A * T * (2*C/v) := by
  let B := G/A*T
  have hB : 0 ≤ B := by positivity
  have hi : IntegrableOn (fun p : Level => B*((p : ℝ)^2)⁻¹) (cutoffBand v) (freeMeasure D) := by
    apply (((cutoffInvSquareMemLp (ν := freeMeasure D) hv 1).integrable le_rfl).const_mul B)
      |>.integrableOn.congr_fun _ (cutoffBand_measurable _)
    intro p hp
    simp only [max_eq_left (show v ≤ (p : ℝ) from hp)]
  have h0 : ∀ᵐ (p : Level) ∂(freeMeasure D).restrict (cutoffBand v),
      0 ≤ weight v p*φ p*meanHessianCovariance D p := by
    filter_upwards [ae_restrict_mem (cutoffBand_measurable v)] with p hp
    exact mul_nonneg (mul_nonneg (by unfold weight; positivity) (hφ p hp).1)
      (traceChain D hN ht p).1
  calc
    _ ≤ ∫ p in cutoffBand v, B*((p : ℝ)^2)⁻¹ ∂freeMeasure D := by
      apply integral_mono_of_nonneg h0 hi
      filter_upwards [hSlope, ae_restrict_mem (cutoffBand_measurable v)] with p hp hp'
      refine (scalarWeightedTrace_pointwise D hN ht hv hp' hA (hφ p hp').1
        (hφ p hp').2 (hCDF p hp')).trans ?_
      exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (G/A)*((p : ℝ)^2)⁻¹))
        |>.trans_eq (by unfold B; ring)
    _ = B * (∫ p in cutoffBand v, ((p : ℝ)^2)⁻¹ ∂freeMeasure D) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (cutoffBand_invSquare hv hv1 hC hm) hB

end
end SKSharp.Thermal
