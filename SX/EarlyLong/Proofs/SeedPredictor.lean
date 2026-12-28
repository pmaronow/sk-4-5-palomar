module
public import SX.EarlyLong.Statements.Seed

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set Filter SKUpper

private theorem variance_integrable_finite (D : Trial) (η : Measure Level)
    [IsFiniteMeasure η] : Integrable (varianceIntegrand D) η := by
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

private theorem curvature_aesm {D : Trial} (clock : VarianceClockGeometry D) (i : ℕ)
    (far Cv : ℝ) (hC : ScalarNearBandOn D i far Cv) (η : Measure Level)
    (hdom : η ≤ (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior)) :
    AEStronglyMeasurable (fun q => rightCurvature D (varianceMap D q)) η := by
  have hcont : ContinuousOn (rightCurvature D) (closure (scalarNearBand D i far)) :=
    hC.1.2.2.2.1
  have hvm : Continuous (varianceMap D) := hC.2.2.1
  have hmaps : MapsTo (varianceMap D) (hardNear D i far)
      (closure (scalarNearBand D i far)) :=
    fun q hq => subset_closure (Set.mem_image_of_mem (varianceMap D) hq)
  have hg : ContinuousOn (fun q => rightCurvature D (varianceMap D q))
      (hardNear D i far) :=
    hcont.comp hvm.continuousOn hmaps
  have hp : MeasurableSet (physicalInterior : Set Level) :=
    measurable_subtype_coe measurableSet_Ioo
  have hmeas : MeasurableSet (hardNear D i far ∩ physicalInterior) :=
    (SKSharp.UpperFlank.hardNear_measurable clock i far).inter hp
  have hS : AEStronglyMeasurable (fun q => rightCurvature D (varianceMap D q))
      ((freeMeasure D).restrict (hardNear D i far ∩ physicalInterior)) :=
    (hg.mono inter_subset_left).aestronglyMeasurable hmeas
  exact hS.mono_measure hdom

public theorem SeedPredictor : SKSharp.EL.SeedPredictorStatement := by
  intro β R far x
  obtain ⟨Cv, _, hC⟩ := x.regular
  have hfree : IsFiniteMeasure (freeMeasure x.s.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite x.s.D.profile.val x.s.D.s
  have hfin : IsFiniteMeasure x.η :=
    ⟨lt_of_le_of_lt (x.dom univ) (measure_lt_top _ _)⟩
  have hV : AEStronglyMeasurable (fun q => x.s.variance q) x.η :=
    (variance_integrable_finite x.s.D x.η).aestronglyMeasurable
  have hg := curvature_aesm x.s.clock x.i far Cv hC x.η x.dom
  unfold SKSharp.EL.Site.predictor
  exact (aestronglyMeasurable_const.mul hg).mul hV

end SKSharp.EarlyLong.Proofs
