module
public import SX.EarlyLong.Statements.Seed

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set Filter SKUpper SKSharp.UpperFlank

private theorem seedVarianceIntegrable (D : Trial) (η : Measure Level) [IsFiniteMeasure η] :
    Integrable (varianceIntegrand D) η := by
  apply (QuantitativeFollowup.integrable_variance_vectorSelfOverlap D.positiveSize
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) η).congr
  filter_upwards with q
  have hMean := QuantitativeFollowup.integral_vectorSelfOverlap_eq_mean D.positiveSize
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  unfold varianceIntegrand centeredSelf
  rw [ProbabilityTheory.variance_eq_integral
    (QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β
      (oldTime D) (oldTimeBound D) q).aemeasurable]
  change (∫ z, (selfOverlap D q z - ∫ x, selfOverlap D q x ∂physicalLaw D)^2
    ∂physicalLaw D) = _
  rw [show (∫ x, selfOverlap D q x ∂physicalLaw D) = expectedSelfOverlap D q from hMean]

private theorem seedPredictor_abs_le (s : SKSharp.EL.Site) (q : Level) (b : ℝ)
    (hq : |rightCurvature s.D (varianceMap s.D q)| ≤ b) :
    |s.predictor q| ≤ b / 2 * varianceIntegrand s.D q := by
  have hbl := SKSharp.blendRange s.D s.time.1
  have h1 : SKSharp.blend s.D ^ 2 ≤ 1 := by nlinarith [hbl.1, hbl.2]
  have hV : 0 ≤ varianceIntegrand s.D q := by
    unfold varianceIntegrand
    exact integral_nonneg fun z => sq_nonneg _
  have hX : SKSharp.blend s.D ^ 2 / 2 * |rightCurvature s.D (varianceMap s.D q)| ≤ b / 2 := by
    calc SKSharp.blend s.D ^ 2 / 2 * |rightCurvature s.D (varianceMap s.D q)|
        ≤ 1 / 2 * b := mul_le_mul (by linarith) hq (abs_nonneg _) (by norm_num)
      _ = b / 2 := by ring
  have hpred : s.predictor q = SKSharp.blend s.D ^ 2 / 2 *
      rightCurvature s.D (varianceMap s.D q) * varianceIntegrand s.D q := rfl
  rw [hpred, abs_mul, abs_mul, abs_of_nonneg hV,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ SKSharp.blend s.D ^ 2 / 2)]
  exact mul_le_mul_of_nonneg_right hX hV

public theorem SeedMask : SKSharp.EL.SeedMaskStatement := by
  unfold SKSharp.EL.SeedMaskStatement SKSharp.EL.MaskTestStatement
  intro s η P c k hsub hc hk hEq hpm herr hbound j E b hE hb hCurv
  dsimp only
  have : IsFiniteMeasure (freeMeasure s.D) := by
    unfold freeMeasure
    infer_instance
  have : IsFiniteMeasure (η.restrict E) :=
    isFiniteMeasure_of_le _ ((Measure.restrict_le_self).trans hsub)
  have hVint : Integrable (varianceIntegrand s.D) (η.restrict E) :=
    seedVarianceIntegrable s.D (η.restrict E)
  have hV0 : 0 ≤ integratedVariance s.D (η.restrict E) := by
    unfold integratedVariance
    exact integral_nonneg fun q => integral_nonneg fun z => sq_nonneg _
  have hpred_bd : ∀ᵐ q ∂(η.restrict E), ‖s.predictor q‖ ≤ b / 2 * varianceIntegrand s.D q := by
    filter_upwards [hCurv] with q hq
    rw [Real.norm_eq_abs]
    exact seedPredictor_abs_le s q b hq
  have hpm' : AEStronglyMeasurable s.predictor (η.restrict E) :=
    hpm.mono_measure Measure.restrict_le_self
  have hpred_int : Integrable s.predictor (η.restrict E) :=
    Integrable.mono' (hVint.const_mul (b / 2)) hpm' hpred_bd
  have herrθ : Integrable s.error (η.restrict E) := herr.mono_measure Measure.restrict_le_self
  have hEqθ : ∀ᵐ q ∂(η.restrict E), earlyCorrectedMean s.D P q = s.error q - s.predictor q :=
    ae_restrict_of_ae hEq
  have hecm_int : Integrable (earlyCorrectedMean s.D P) (η.restrict E) :=
    (herrθ.sub hpred_int).congr (hEqθ.mono fun q hq => hq.symm)
  have hpt : ∀ᵐ q ∂(η.restrict E),
      |earlyCorrectedMean s.D P q| ≤ |s.error q| + b / 2 * varianceIntegrand s.D q := by
    filter_upwards [hEqθ, hpred_bd] with q hq hp
    rw [hq]
    have h1 : |s.error q - s.predictor q| ≤ |s.error q| + |s.predictor q| := abs_sub _ _
    rw [Real.norm_eq_abs] at hp
    linarith
  have hR : Integrable (fun q => |s.error q| + b / 2 * varianceIntegrand s.D q) (η.restrict E) :=
    herrθ.abs.add (hVint.const_mul (b / 2))
  have hstep1 : (∫ q, |earlyCorrectedMean s.D P q| ∂(η.restrict E)) ≤
      (∫ q, |s.error q| ∂(η.restrict E)) + b / 2 * integratedVariance s.D (η.restrict E) := by
    have h2 := integral_mono_ae hecm_int.abs hR hpt
    rw [integral_add herrθ.abs (hVint.const_mul (b / 2)), integral_const_mul] at h2
    have hVeq : ∫ q, varianceIntegrand s.D q ∂(η.restrict E)
        = integratedVariance s.D (η.restrict E) := rfl
    rw [hVeq] at h2
    exact h2
  have hθerr : (∫ q, |s.error q| ∂(η.restrict E)) ≤ ∫ q, |s.error q| ∂η :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun q => abs_nonneg (s.error q)) herr.abs
  refine ⟨?_, hecm_int, ?_⟩
  · rw [Measure.sub_self]
    simp [integratedVariance]
  · have hscale : earlyMeanScale s.D false j = earlyMeanScale s.D false 0 := rfl
    have hlog : earlyMeanLog s.D false j k = s.L ^ k := rfl
    rw [hscale, hlog]
    have hL : 1 ≤ s.L := upperLogSize_ge_one _
    have hLk : 1 ≤ s.L ^ k := Real.one_le_rpow hL hk
    have hM : 1 ≤ c * s.L ^ k := by nlinarith
    have hbV : 0 ≤ b * integratedVariance s.D (η.restrict E) := mul_nonneg hb hV0
    have hD : b / 2 * integratedVariance s.D (η.restrict E)
        ≤ c * s.L ^ k * (b * integratedVariance s.D (η.restrict E)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hM) hbV]
    have hexp : c * s.L ^ k * (earlyMeanScale s.D false 0 + b * integratedVariance s.D (η.restrict E))
        = c * s.L ^ k * earlyMeanScale s.D false 0
          + c * s.L ^ k * (b * integratedVariance s.D (η.restrict E)) := by ring
    linarith [hstep1, hθerr, hbound, hD, hexp]

end SKSharp.EarlyLong.Proofs
