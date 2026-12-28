module
public import SKUpper.Statements.VI.StableTraceParts

public theorem SKUpper.stableTraceEndpointFixedCovarianceRange_of_deps : SKUpper.StableTraceEndpointFixedCovarianceRangeStatement := by
  intro D h
  let ht := SKUpper.stableTimeRange D h
  let R := SKUpper.stableRestRow D ht
  let B := SKUpper.stableCenteredRest D ht
  let P := SKUpper.stableRestLaw D ht
  have ha : D.s ∈ Set.Ioo (0 : ℝ) 1 := by
    exact ⟨D.floorRange.1, lt_of_le_of_lt D.floorRange.2 (by norm_num)⟩
  have htime : SKUpper.oldTime D < 1 := by
    have hr := ht.1
    dsimp [SKUpper.oldTime]
    linarith
  have hmin : ∀ ν ∈ QuantitativePaper.scalarFloor D.s,
      QuantitativePaper.vectorMeasureFunctional D.N D.profile.val D.β
        (SKUpper.oldTime D) D.s ≤
      QuantitativePaper.vectorMeasureFunctional D.N ν D.β
        (SKUpper.oldTime D) D.s := by
    intro ν hν
    exact h.2.2.2.2 ⟨ν, hν⟩
  have hone : SKUpper.freeMeasure D {(1 : SKUpper.Level)} = 0 := by
    change QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s
      {(1 : Paper.Overlap)} = 0
    exact QuantitativeFollowup.followupCavity_minimizer_no_upper_atom
      D.positiveSize D.profile.val D.β (SKUpper.oldTime D) D.s
      D.positiveBeta.ne' htime ha D.profile.property hmin
  have hF : Measurable (QuantitativeFollowup.cavityRestOverlapPath R D.profile.val) :=
    QuantitativeFollowup.measurable_cavityRestOverlapPath R D.profile.val
  have hbound : ∀ ω, ‖QuantitativeFollowup.cavityRestOverlapPath R D.profile.val ω‖ ≤ 1 :=
    QuantitativeFollowup.cavityRestOverlapPath_norm_le R D.profile.val
  refine ⟨hone, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    change QuantitativeFollowup.cavityRestSelfOverlap R D.profile.val 0 ω = 0
    exact QuantitativeFollowup.cavityRestSelfOverlap_zero R D.profile.val ω
  · change MeasureTheory.StronglyMeasurable (QuantitativeFollowup.cavityRestL2Process R D.profile.val D.s)
    exact (FourPapersCommon.measurable_overlapCenteredL2Process
      (QuantitativeFollowup.anisotropicMeasureSampleLaw R D.profile.val D.s)
      (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
      (QuantitativeFollowup.cavityRestOverlapPath R D.profile.val) hF).stronglyMeasurable
  · change MeasureTheory.MemLp (QuantitativeFollowup.cavityRestL2Process R D.profile.val D.s) 2
      (QuantitativeFollowup.anisotropicMeasureSampleLaw R D.profile.val D.s)
    exact FourPapersCommon.memLp_overlapCenteredL2Process
      (QuantitativeFollowup.anisotropicMeasureSampleLaw R D.profile.val D.s)
      (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
      (QuantitativeFollowup.cavityRestOverlapPath R D.profile.val) hF
      1 (by norm_num) hbound
  · filter_upwards [] with ω
    change QuantitativeFollowup.cavityRestL2Process R D.profile.val D.s ω ∈
      FourPapersCommon.endpointFixedL2
        (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
    exact FourPapersCommon.overlapCenteredL2Process_mem_endpoint
      (QuantitativeFollowup.anisotropicMeasureSampleLaw R D.profile.val D.s)
      (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
      (QuantitativeFollowup.cavityRestOverlapPath R D.profile.val) hF
      1 (by norm_num) hbound
      (fun ω => QuantitativeFollowup.cavityRestSelfOverlap_zero R D.profile.val ω)
      hone ω
  · intro v
    change QuantitativeFollowup.cavityRestCovarianceFull R D.profile.val D.s v ∈
      FourPapersCommon.endpointFixedL2
        (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
    exact QuantitativeFollowup.cavityRestCovarianceFull_range
      R D.profile.val D.s hone v
