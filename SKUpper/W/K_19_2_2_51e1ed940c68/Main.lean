module
public import SKUpper.Statements.VI.StableTraceParts

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativeFollowup ProbabilityTheory
open scoped Topology

namespace SKUpper

theorem stableTraceCovarianceTrace_of_deps : StableTraceCovarianceTraceStatement := by
  intro D h
  let ht := stableTimeRange D h
  let R := stableRestRow D ht
  let P := stableRestLaw D ht
  let B := stableCenteredRest D ht
  let J := stableResponse D ht
  let V := stableRestVariance D ht
  let restCovariance := cavityRestCovarianceFull R D.profile.val D.s
  let quadratic := fun ω => inner ℝ (stableCompression D (B ω))
    (J (stableCompression D (B ω)))
  have ha : D.s ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨D.floorRange.1, lt_of_le_of_lt D.floorRange.2 (by norm_num)⟩
  have hmin : ∀ ν ∈ QuantitativePaper.scalarFloor D.s,
      QuantitativePaper.vectorMeasureFunctional D.N D.profile.val D.β
        (1 - D.ρ) D.s ≤
      QuantitativePaper.vectorMeasureFunctional D.N ν D.β (1 - D.ρ) D.s := by
    intro ν hν
    simpa [fieldFunctional] using (h.2.2.2.2 ⟨ν, hν⟩)
  have hone : freeMeasure D {(1 : Level)} = 0 := by
    simpa [freeMeasure] using
      QuantitativeFollowup.followupCavity_minimizer_no_upper_atom D.positiveSize
        D.profile.val D.β (1 - D.ρ) D.s D.positiveBeta.ne'
        (by linarith [ht.1]) ha D.profile.property hmin
  have hone' : QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s
      {(1 : Paper.Overlap)} = 0 := by
    simpa [freeMeasure] using hone
  have hdata := QuantitativeFollowup.followup_cavity_covariance_trace_data
    (D.N - 1) D.β D.ρ D.positiveBeta ht D.profile.val D.s
    (stableFloorRange D) D.profile.property hone'
  have hpos : IsPositiveTraceClass restCovariance := by
    simpa [restCovariance, R, stableRestRow, stableRestSize,
      QuantitativeFollowup.followupCavityCovarianceMinus,
      QuantitativeFollowup.cavityRestCovarianceFull] using hdata.1
  have htrace : HasFinitePositiveTrace.{0,0} restCovariance V := by
    simpa [restCovariance, V, R, stableRestVariance, stableRestRow, stableRestSize,
      QuantitativeFollowup.followupCavityCovarianceMinus,
      QuantitativeFollowup.followupCavityVarianceMinus,
      QuantitativeFollowup.cavityRestCovarianceFull,
      QuantitativeFollowup.cavityRestVariance] using hdata.2.1
  have hrange : V ∈ Icc (0 : ℝ) 1 := by
    simpa [V, stableRestVariance, stableRestRow, stableRestSize,
      QuantitativeFollowup.followupCavityVarianceMinus,
      QuantitativeFollowup.cavityRestVariance] using hdata.2.2.1
  have hvar : V = ∫ q, ProbabilityTheory.variance (stableRestSquare D ht q) P
      ∂freeMeasure D := by
    rfl
  have hnorm : V = ∫ ω, ‖B ω‖ ^ 2 ∂P := by
    have hbase := QuantitativeFollowup.cavityRestVariance_eq_integral_norm_sq
      R D.profile.val D.s hone'
    calc
      V = QuantitativeFollowup.cavityRestVariance R D.profile.val D.s := rfl
      _ = ∫ ω, ‖QuantitativeFollowup.cavityRestEndpointProcess R D.profile.val D.s ω‖ ^ 2
          ∂QuantitativeFollowup.anisotropicMeasureSampleLaw R D.profile.val D.s := hbase
      _ = ∫ ω, ‖QuantitativeFollowup.cavityRestL2Process R D.profile.val D.s ω‖ ^ 2
          ∂QuantitativeFollowup.anisotropicMeasureSampleLaw R D.profile.val D.s := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω =>
          congrArg (fun x : Lp ℝ 2 (QuantitativeFollowup.parisiFreeMeasure
              D.profile.val D.s) => ‖x‖ ^ 2)
            (QuantitativeFollowup.cavityRestEndpointProcess_coe
              R D.profile.val D.s hone' ω)
      _ = ∫ ω, ‖B ω‖ ^ 2 ∂P := rfl
  have hX : MemLp (QuantitativeFollowup.cavityRestEndpointProcess R D.profile.val D.s)
      2 (QuantitativeFollowup.anisotropicMeasureSampleLaw R D.profile.val D.s) :=
    QuantitativeFollowup.memLp_cavityRestEndpointProcess R D.profile.val D.s
  have hXmeas : Measurable (QuantitativeFollowup.cavityRestEndpointProcess
      R D.profile.val D.s) :=
    QuantitativeFollowup.measurable_cavityRestEndpointProcess R D.profile.val D.s
  have hqmeas : AEStronglyMeasurable
      (fun ω => inner ℝ (QuantitativeFollowup.cavityRestEndpointProcess
        R D.profile.val D.s ω)
        (stableResponse D ht (QuantitativeFollowup.cavityRestEndpointProcess
          R D.profile.val D.s ω)))
      (QuantitativeFollowup.anisotropicMeasureSampleLaw R D.profile.val D.s) := by
    exact ((continuous_id.inner (stableResponse D ht).continuous).measurable.comp hXmeas).aestronglyMeasurable
  have hqbound (ω : stableRestSample D) :
      ‖inner ℝ (QuantitativeFollowup.cavityRestEndpointProcess R D.profile.val D.s ω)
        (stableResponse D ht (QuantitativeFollowup.cavityRestEndpointProcess
          R D.profile.val D.s ω))‖ ≤
      ‖stableResponse D ht‖ *
        ‖QuantitativeFollowup.cavityRestEndpointProcess R D.profile.val D.s ω‖ ^ 2 := by
    calc
      _ ≤ ‖QuantitativeFollowup.cavityRestEndpointProcess R D.profile.val D.s ω‖ *
          ‖stableResponse D ht (QuantitativeFollowup.cavityRestEndpointProcess
            R D.profile.val D.s ω)‖ := norm_inner_le_norm _ _
      _ ≤ ‖QuantitativeFollowup.cavityRestEndpointProcess R D.profile.val D.s ω‖ *
          (‖stableResponse D ht‖ *
            ‖QuantitativeFollowup.cavityRestEndpointProcess R D.profile.val D.s ω‖) :=
          mul_le_mul_of_nonneg_left ((stableResponse D ht).le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hqint : Integrable (fun ω => inner ℝ
      (QuantitativeFollowup.cavityRestEndpointProcess R D.profile.val D.s ω)
      (stableResponse D ht (QuantitativeFollowup.cavityRestEndpointProcess
        R D.profile.val D.s ω)))
      (QuantitativeFollowup.anisotropicMeasureSampleLaw R D.profile.val D.s) := by
    exact (hX.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul
      ‖stableResponse D ht‖ |>.mono' hqmeas (Filter.Eventually.of_forall hqbound)
  have hqintTarget : Integrable quadratic P := by
    change Integrable (fun ω => inner ℝ
      (QuantitativeFollowup.cavityRestEndpointProcess R D.profile.val D.s ω)
      (stableResponse D ht (QuantitativeFollowup.cavityRestEndpointProcess
        R D.profile.val D.s ω)))
      (QuantitativeFollowup.anisotropicMeasureSampleLaw R D.profile.val D.s)
    exact hqint
  have hresponse : stableResponseTrace D ht = ∫ ω, quadratic ω ∂P := by
    rfl
  have hsum : ∀ (ι : Type) [Countable ι]
      (b : HilbertBasis ι ℝ (stableTransportSpace D)),
      HasSum (fun i => inner ℝ
        (J (cavityRestCovariance R D.profile.val D.s (b i))) (b i))
        (stableResponseTrace D ht) := by
    intro ι hι b
    exact QuantitativeFollowup.cavityRestResponseTrace_hasSum R
      (stableScalarBeta D) (stableScalarBeta_ne D ht) D.profile.val D.s
      (stableFloorRange D) D.profile.property b
  exact ⟨hpos, htrace, hvar, hnorm, hrange, hqintTarget,
    hresponse, hsum⟩

end SKUpper
