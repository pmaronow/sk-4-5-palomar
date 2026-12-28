module
public import SKUpper.Native.PhysicalDictionary
public import QuantitativeFollowup.VectorKernelScoreCentering
public import QuantitativePaper.VectorLocalScoreVariance
public import QuantitativePaper.VectorMeasureAffineScoreVarianceBound

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup

namespace SKUpper

theorem scoreUnits_of_native : ScoreUnitsStatement := by
  intro D hρ q
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  let μ := D.profile.val
  let P := physicalLaw D
  let V := brownianPast D q
  let Y := spinScore D q
  have hV := vectorSpinPast_le D.N (q : ℝ).toNNReal
  let : IsProbabilityMeasure P :=
    vectorMeasureSpinPathLaw_probability μ D.β (oldTime D) D.s (oldTimeBound D)
  refine ⟨integral_vectorMeasureOverlapScore_eq_half_mean μ D.β (oldTime D) D.s
    D.positiveBeta.ne' ht q, ?_⟩
  have hMean : P[Y | V] =ᵐ[P] fun z => selfOverlap D q z / 2 :=
    condExp_vectorMeasureOverlapScore μ D.β (oldTime D) D.s D.positiveBeta.ne' ht q
  let F := fun z : VectorDisorderBrownianSample D.N =>
    vectorMeasureCovarianceQuadratic μ D.β (oldTime D) D.s (oldTimeBound D) q z
      (spinMean D q z)
  have hF : Measurable F := by
    apply measurable_vectorMeasureCovarianceQuadratic_random
    intro i
    exact (adapted_vectorMeasureSpinMean_component μ D.β (oldTime D) (oldTimeBound D) q i).mono
      ((vectorBrownianFiltration D.N).le _) le_rfl
  have hCondVar : condVar V Y P =ᵐ[P] fun z => F z.1 / (D.N : ℝ)^2 :=
    condVar_vectorMeasureOverlapScore μ D.β (oldTime D) D.s D.positiveBeta.ne' ht q
  calc
    longitudinal D q = ∫ z, (Y z - P[Y | V] z)^2 ∂P := by
      apply integral_congr_ae
      filter_upwards [hMean] with z hz
      dsimp [centeredScore, Y]
      rw [hz]
    _ = ∫ z, condVar V Y P z ∂P := (integral_condExp hV).symm
    _ = ∫ z, F z.1 / (D.N : ℝ)^2 ∂P := integral_congr_ae hCondVar
    _ = _ := by
      rw [integral_div]
      change (∫ z, F z.1 ∂vectorMeasureSpinPathLaw μ D.β (oldTime D) D.s (oldTimeBound D)) /
        (D.N : ℝ)^2 = _
      rw [integral_vectorMeasureSpinPathLaw_sample μ D.β (oldTime D) D.s (oldTimeBound D) F hF]
      rfl

end SKUpper
