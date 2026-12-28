module
public import ShortThermalIntegrate
public import SKUpper.Assemblies.Native
public import SKUpper.Statements.II.WeightedPlantedVarianceParts
public import QuantitativePaper.VectorScoreVarianceSignedL2
public import FourPapersCommon.BoundedVarianceConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal Topology

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

private instance : IsFiniteMeasure (freeMeasure D) :=
  parisiFreeMeasure_finite D.profile.val D.s

def freeScore (f : Level → ℝ) : Sample D → ℝ :=
  vectorMeasureWeightedOverlapScore D.profile.val D.s D.β (oldTime D) (oldTimeBound D) f

def scoreEnergy (q : Level) : ℝ := meanHessianSquare D q / cdf D q

theorem cdf_positive (q : Level) : 0 < cdf D q :=
  D.floorRange.1.trans_le
    (parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property q)

theorem meanHessianSquare_eq (q : Level) :
    meanHessianSquare D q =
      (∫ x : VectorDisorderBrownianSample D.N,
        vectorMeasureHessianEnergy D.profile.val D.β (oldTime D) (oldTimeBound D) q x
        ∂vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) / (D.N : ℝ)^2 := by
  unfold meanHessianSquare
  congr 1
  calc
    _ = ∫ z : Sample D, vectorMeasureHessianEnergy D.profile.val D.β (oldTime D)
        (oldTimeBound D) q z.1 ∂physicalLaw D := by
      apply integral_congr_ae
      exact .of_forall fun z => by
        simpa [spinHessian, vectorMeasureHessianEnergy] using
          plantedLimitNative.2 D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1
    _ = _ := integral_vectorMeasureSpinPathLaw_sample D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) _ (measurable_vectorMeasureHessianEnergy _ _ _ _ _)

theorem scoreEnergy_nonneg (q : Level) : 0 ≤ scoreEnergy D q := by
  rw [scoreEnergy, meanHessianSquare_eq]
  exact div_nonneg (div_nonneg (integral_nonneg fun z =>
    (vectorMeasureHessianEnergy_nonneg_le _ _ _ _ _ z).1) (sq_nonneg _)) (cdf_positive D q).le

theorem scoreEnergy_measurable (hN : 2 ≤ D.N) (ht : 0 < D.ρ) : Measurable (scoreEnergy D) :=
  ((native.spin.2.2.1 D hN ht).1.measurable).div
    ((Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe)

theorem scoreEnergy_integrable (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Integrable (scoreEnergy D) (freeMeasure D) := by
  have hH := (native.spin.2.2.1 D hN ht).1
  rcases (isCompact_range hH).bddAbove with ⟨C,hC⟩
  refine Integrable.of_bound (scoreEnergy_measurable D hN ht).aestronglyMeasurable
    (C/D.s) (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (scoreEnergy_nonneg D q)]
  have hQ : 0 ≤ meanHessianSquare D q := by
    rw [meanHessianSquare_eq]
    exact div_nonneg (integral_nonneg fun z =>
      (vectorMeasureHessianEnergy_nonneg_le _ _ _ _ _ z).1) (sq_nonneg _)
  have hCQ := hC (mem_range_self q)
  exact div_le_div₀
    (hQ.trans hCQ) hCQ D.floorRange.1
    (parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property q)

theorem freeScore_variance (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {f : Level → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ q, |f q| ≤ K) :
    variance (freeScore D f) (physicalLaw D) ≤
      ∫ q, f q ^ 2 * scoreEnergy D q ∂freeMeasure D := by
  let ν := freeMeasure D
  let μ := physicalLaw D
  let g := scoreEnergy D
  have ht' : oldTime D < 1 := by unfold oldTime; linarith
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  obtain ⟨fₙ, hcont, hfb, hlim⟩ :=
    FourPapersCommon.exists_continuous_bounded_ae_approximation ν f hf K hK hb
  have hx := QuantitativeFollowup.tendsto_variance_weighted_score_of_bounded_kernel_ae
    (n := D.N) D.profile.val D.s D.β (oldTime D) (oldTimeBound D) hs fₙ f
    (fun n => (hcont n).measurable) hf K hK hfb hb hlim
  have hgm := scoreEnergy_measurable D hN ht
  have hgi := scoreEnergy_integrable D hN ht
  have hy : Tendsto (fun n => ∫ q, fₙ n q ^ 2 * g q ∂ν) atTop
      (𝓝 (∫ q, f q ^ 2 * g q ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun q => K^2 * g q)
    · intro n
      exact (((hcont n).measurable.pow_const 2).mul hgm).aestronglyMeasurable
    · exact hgi.const_mul (K^2)
    · intro n
      filter_upwards with q
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (scoreEnergy_nonneg D q)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hfb n q) 2)
        (scoreEnergy_nonneg D q)
    · filter_upwards [hlim] with q hq
      exact (hq.pow 2).mul tendsto_const_nhds
  have hbound (n : ℕ) : variance (freeScore D (fₙ n)) μ ≤ ∫ q, fₙ n q ^ 2 * g q ∂ν := by
    have hV := plantedLimitNative.1 D.positiveSize D.profile.val D.s D.β (oldTime D)
      D.positiveBeta.ne' ht' ⟨D.floorRange.1,hs.2⟩ D.profile.property
      (fₙ n) (hcont n) K hK (hfb n)
    apply hV.trans_eq
    rw [vectorMeasureScoreEnergyBudget, div_eq_mul_inv, mul_comm, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    rw [show g q = meanHessianSquare D q / cdf D q from rfl, meanHessianSquare_eq]
    simp only [div_eq_mul_inv, SKUpper.cdf]
    ring
  exact le_of_tendsto_of_tendsto hx hy (.of_forall hbound)

def bandScoreEnergy (v : ℝ) : ℝ :=
  ∫ q in cutoffBand v, scoreEnergy D q ∂freeMeasure D

theorem bandScoreEnergy_nonneg (v : ℝ) : 0 ≤ bandScoreEnergy D v :=
  integral_nonneg (scoreEnergy_nonneg D)

theorem freeScore_variance_band (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {v : ℝ}
    {f : Level → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ q, |f q| ≤ K)
    (hzero : ∀ q ∉ cutoffBand v, f q = 0) :
    variance (freeScore D f) (physicalLaw D) ≤ K^2 * bandScoreEnergy D v := by
  refine (freeScore_variance D hN ht hf hK hb).trans ?_
  have he : (∫ q, f q ^ 2 * scoreEnergy D q ∂freeMeasure D) =
      ∫ q in cutoffBand v, f q ^ 2 * scoreEnergy D q ∂freeMeasure D := by
    rw [← integral_indicator (cutoffBand_measurable _)]
    apply integral_congr_ae
    filter_upwards with q
    by_cases hq : q ∈ cutoffBand v
    · rw [indicator_of_mem hq]
    · rw [indicator_of_notMem hq, hzero q hq]; ring
  rw [he, bandScoreEnergy, ← integral_const_mul]
  exact setIntegral_mono_of_nonneg (fun q _ => mul_nonneg (sq_nonneg _) (scoreEnergy_nonneg D q))
    (fun q _ => mul_le_mul_of_nonneg_right (by
      rw [← sq_abs (f q)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb q) 2) (scoreEnergy_nonneg D q))
    ((scoreEnergy_integrable D hN ht).const_mul (K^2)).integrableOn

theorem weightedPlantedScore_affine (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {f : Level → ℝ}
    (hf : Integrable f (freeMeasure D)) :
    weightedPlantedScore D f = fun z => 2 * freeScore D f z -
      ∫ q, f q * expectedSelfOverlap D q ∂freeMeasure D := by
  have hqM : Measurable (expectedSelfOverlap D) := (native.spin.2.2.1 D hN ht).2.1.measurable
  have hqI : Integrable (fun q => f q * expectedSelfOverlap D q) (freeMeasure D) := by
    refine hf.mul_bdd (c := 1) hqM.aestronglyMeasurable (.of_forall fun q => ?_)
    have hq := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
    change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at hq
    exact (Real.norm_of_nonneg hq.1).le.trans hq.2
  funext z
  have hz : Integrable (fun q => f q * spinScore D q z) (freeMeasure D) := by
    refine hf.mul_bdd (c := 3/2) ?_ (.of_forall fun q => ?_)
    · exact (continuous_vectorMeasureOverlapScore_path D.profile.val D.β (oldTime D)
        (oldTimeBound D) z).measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have he (q : Level) : f q * (2 * spinScore D q z - expectedSelfOverlap D q) =
      2 * (f q * spinScore D q z) - f q * expectedSelfOverlap D q := by ring
  unfold weightedPlantedScore
  simp_rw [he]
  rw [integral_sub (hz.const_mul 2) hqI, integral_const_mul]
  rfl

theorem plantedScore_variance_band (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {v : ℝ}
    {f : Level → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ q, |f q| ≤ K)
    (hzero : ∀ q ∉ cutoffBand v, f q = 0) :
    variance (weightedPlantedScore D f) (physicalLaw D) ≤ 4*K^2 * bandScoreEnergy D v := by
  let : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hi : Integrable f (freeMeasure D) := Integrable.of_bound hf.aestronglyMeasurable K
    (.of_forall fun q => by rw [Real.norm_eq_abs]; exact hb q)
  have hm : Measurable (freeScore D f) :=
    measurable_vectorMeasureWeightedOverlapScore D.profile.val D.s D.β (oldTime D)
      (oldTimeBound D) f hf
  rw [weightedPlantedScore_affine D hN ht hi,
    variance_sub_const (hm.const_mul 2).aestronglyMeasurable, variance_const_mul]
  exact (mul_le_mul_of_nonneg_left (freeScore_variance_band D hN ht hf hK hb hzero)
    (sq_nonneg (2 : ℝ))).trans_eq (by ring)

end
end SKSharp.Thermal
