module
public import SKUpper.Statements.I.ProfileContinuity
public import SKUpper.Statements.I.ObservedPastIdentification
public import FRSB.CDFMeasureExt
public import FRSB.PotentialMeasureContinuity
public import QuantitativeFollowup.ScalarProcessContinuity
public import QuantitativePaper.VectorMeanProductMovingTime
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal BigOperators

namespace SKUpper

private theorem tendsto_profile_of_cdf {μ : Paper.ParisiMeasure}
    {μs : ℕ → Paper.ParisiMeasure}
    (h : Tendsto (fun j => Paper.parisiCDFDistance (μs j) μ) atTop (𝓝 0)) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ν hν
  obtain ⟨ψ, hψ, hlim⟩ := hν.tendsto_subseq
  apply FRSB.eq_of_parisiCDFDistance_eq_zero ν μ
  exact tendsto_nhds_unique
    ((FRSB.continuous_parisiCDFDistance_left μ).continuousAt.tendsto.comp hlim)
    (h.comp hψ.tendsto_atTop)

private theorem compact_profile_limit {μ : Paper.ParisiMeasure}
    {μs : ℕ → Paper.ParisiMeasure} {f : Paper.ParisiMeasure × Level → ℝ}
    (hf : Continuous f) (hμ : Tendsto μs atTop (𝓝 μ)) :
    TendstoUniformly (fun j q => f (μs j, q)) (fun q => f (μ, q)) atTop := by
  let g (ν : Paper.ParisiMeasure) : C(Level, ℝ) :=
    ⟨fun q => f (ν, q), hf.comp (continuous_const.prodMk continuous_id)⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g hf
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp (hg.continuousAt.tendsto.comp hμ)

theorem vectorFieldProfileContinuity_of_native : VectorFieldProfileContinuityStatement := by
  intro D μ hμ
  refine ⟨QuantitativePaper.tendstoUniformly_vectorMeasureTailPotential_of_CDFDistance
    D.profile.val D.β (oldTime D) (oldTimeBound D) hμ,
    QuantitativePaper.tendstoUniformly_vectorMeasureGradient_of_CDFDistance
      D.profile.val D.β (oldTime D) (oldTimeBound D) hμ, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hmajor := hμ.const_mul ((3 / 2 : ℝ) * ((1 - oldTime D) * D.β ^ 2))
  have hbound (j : ℕ) :
      dist (fieldFunctional D.N D.β D.ρ D.s (μ j).val)
        (fieldFunctional D.N D.β D.ρ D.s D.profile.val) ≤
      ((3 / 2 : ℝ) * ((1 - oldTime D) * D.β ^ 2)) *
        Paper.parisiCDFDistance (μ j).val D.profile.val := by
    rw [Real.dist_eq]
    exact QuantitativePaper.vectorMeasureFunctional_CDFDistance_abs_sub_le
      D.N D.positiveSize (μ j).val D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hmajor) (fun _ => dist_nonneg) hbound

theorem profileContinuityConditionalMean_of_deps : ObservedPastIdentificationStatement →
    ProfileContinuityConditionalMeanStatement := by
  intro hobs D ht q i
  have htime : oldTime D < 1 := by unfold oldTime; linarith
  let F : QuantitativePaper.Configuration D.N → ℝ := fun σ => Paper.spinSign (σ i)
  have hversion := hobs.2.2 hobs.1 D ht F
  have hraw := (hversion.2.2.2 q).2.1
  have husual := (hversion.2.2.2 q).2.2
  rw [(hobs.1 D ht q).1] at hraw
  have hmean := QuantitativePaper.vectorMeasureSpinPathLaw_spin_condExp
    D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' htime q i
  exact (hraw.trans hmean).symm.trans husual

theorem vectorMeanProfileContinuity_of_native : VectorMeanProfileContinuityStatement := by
  intro D μ hρ hμ
  have htime : oldTime D < 1 := by unfold oldTime; linarith
  let f (z : Paper.ParisiMeasure × Level) := QuantitativeFollowup.vectorMeanOverlap
    (n := D.N) z.1 D.β (oldTime D) D.s (oldTimeBound D) z.2
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    unfold f QuantitativeFollowup.vectorMeanOverlap
    apply Filter.Tendsto.div_const
    apply tendsto_finsetSum
    intro i _
    simpa only [QuantitativePaper.vectorBaseMeanProduct, pow_two] using
      QuantitativePaper.tendsto_integral_vectorBaseMeanProduct_of_weak_and_time
        D.β (oldTime D) D.s htime
        (continuous_fst.continuousAt : ContinuousAt Prod.fst z)
        (continuous_snd.continuousAt : ContinuousAt Prod.snd z) i i
  exact compact_profile_limit hf (tendsto_profile_of_cdf hμ)

theorem scalarProfileContinuity_of_native : ScalarProfileContinuityStatement := by
  intro β hβ μ μs hCDF
  have hμ := tendsto_profile_of_cdf hCDF
  have hp := FRSB.tendstoUniformlyOn_parisiPotential_of_weak β μ μs hμ
  refine ⟨?_, ?_, (FRSB.continuous_parisiPDEFunctional β 0).continuousAt.tendsto.comp hμ,
    compact_profile_limit (QuantitativeFollowup.continuous_scalarGamma_parameter β hβ.ne') hμ⟩
  · simpa only [Metric.tendstoUniformlyOn_iff, Real.dist_eq, add_sub_add_right_eq_sub] using hp
  · apply FRSB.tendsto_gradientBCF_of_CDFDistance β μ μs
    simpa only [FRSB.parisiCDFDistance_symm μ] using hCDF

theorem profileContinuity_of_deps : ObservedPastIdentificationStatement →
    ProfileContinuityStatement :=
  fun hobs => ⟨vectorFieldProfileContinuity_of_native, vectorMeanProfileContinuity_of_native,
    profileContinuityConditionalMean_of_deps hobs, scalarProfileContinuity_of_native⟩

end SKUpper
