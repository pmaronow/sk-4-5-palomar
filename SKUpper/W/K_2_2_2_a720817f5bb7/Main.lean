module
public import SKUpper.Statements.I.OrdinaryShell
public import QuantitativeFollowup.SmallIntervalDecomposition
public import QuantitativePaper.FreeTraceCutoff
public import HexagonPaper.MeanCovariance

@[expose] public section
noncomputable section

open MeasureTheory Set

public theorem SKUpper.W.K_2_2_2_a720817f5bb7.main :
    SKUpper.OrdinaryShellThermalSplitStatement := by
  intro D hρ hOrd
  dsimp only
  intro hmass
  let M : ℝ := SKUpper.clockMass D.N D.β D.ρ
  have hM : 1 ≤ M := by simpa [M] using hmass
  have ht : SKUpper.oldTime D < 1 := by
    unfold SKUpper.oldTime
    linarith
  have hs : D.s ∈ Ioo (0 : ℝ) 1 :=
    ⟨D.floorRange.1, by linarith [D.floorRange.2]⟩
  have hclock : (D.N : ℝ) * ((1 - SKUpper.oldTime D) * D.β ^ 2) = M := by
    dsimp [M, SKUpper.clockMass, SKUpper.fieldSpeed, SKUpper.oldTime]
    ring
  have hplus : QuantitativeFollowup.logPlus M = Real.log M := by
    unfold QuantitativeFollowup.logPlus
    exact max_eq_left (Real.log_nonneg hM)
  have hmin : ∀ ν ∈ QuantitativePaper.scalarFloor D.s,
      QuantitativePaper.vectorMeasureFunctional D.N D.profile.val D.β
          (SKUpper.oldTime D) D.s ≤
        QuantitativePaper.vectorMeasureFunctional D.N ν D.β (SKUpper.oldTime D) D.s := by
    intro ν hν
    exact hOrd ⟨ν, hν⟩

  have hdecomp := QuantitativeFollowup.smallInterval_defect_decomposition
    (n := D.N) D.positiveSize D.profile.val D.s D.β (SKUpper.oldTime D) D.positiveBeta.ne' ht hs
    D.profile.property hmin
  have htrace0 := QuantitativePaper.vector_free_trace_floor_bound
    (n := D.N) D.positiveSize D.profile.val D.s D.β (SKUpper.oldTime D) D.positiveBeta.ne' ht hs
    D.profile.property hmin
  rw [hclock] at htrace0
  have htrace : QuantitativePaper.vectorInterpolationTraceError (n := D.N)
      D.profile.val D.s D.β (SKUpper.oldTime D) (SKUpper.oldTimeBound D) ≤
        1 / (M * D.s) := by
    change _ ≤ _ at htrace0
    exact htrace0

  have hcov0 := (HexagonPaper.mean_direction_covariance_341
    (n := D.N) D.positiveSize D.profile.val D.s D.β (SKUpper.oldTime D) D.positiveBeta.ne' ht
    D.floorRange D.profile.property hmin).2
  rw [hclock, hplus] at hcov0
  have hcov : QuantitativeFollowup.vectorMeanDirectionCovarianceIntegral (n := D.N)
      D.profile.val D.s D.β (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D) ≤
        341 * (1 + Real.log M) ^ 2 / (M * D.s) := hcov0

  have hvariance := QuantitativeFollowup.vectorIntegratedSelfOverlapVariance_eq_free_integral
    (hn := D.positiveSize) D.profile.val D.s D.β (SKUpper.oldTime D)
    (SKUpper.oldTimeBound D)
  have hvariance' : QuantitativeFollowup.vectorIntegratedSelfOverlapVariance (n := D.N)
      D.profile.val D.s D.β (SKUpper.oldTime D) (SKUpper.oldTimeBound D) =
        (∫ q : SKUpper.Level, ProbabilityTheory.variance (SKUpper.selfOverlap D q)
          (SKUpper.physicalLaw D) ∂SKUpper.freeMeasure D) := by
    simpa only [SKUpper.selfOverlap, SKUpper.physicalLaw, SKUpper.freeMeasure] using hvariance

  have hden : 0 ≤ M * D.s := mul_nonneg (by linarith) D.floorRange.1.le
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM
  have hlogsq : 1 ≤ (1 + Real.log M) ^ 2 := by
    nlinarith [sq_nonneg (Real.log M)]
  have htrace' : QuantitativePaper.vectorInterpolationTraceError (n := D.N)
      D.profile.val D.s D.β (SKUpper.oldTime D) (SKUpper.oldTimeBound D) ≤
        (1 + Real.log M) ^ 2 / (M * D.s) :=
    htrace.trans (div_le_div_of_nonneg_right hlogsq hden)

  change QuantitativePaper.vectorInterpolationDefect (n := D.N) D.profile.val D.s D.β
      (SKUpper.oldTime D) (SKUpper.oldTimeBound D) ≤
    (∫ q : SKUpper.Level, ProbabilityTheory.variance (SKUpper.selfOverlap D q)
      (SKUpper.physicalLaw D) ∂SKUpper.freeMeasure D) +
      683 * (1 + Real.log M) ^ 2 / (M * D.s)
  rw [hdecomp, ← hvariance']
  calc
    _ ≤ (1 + Real.log M) ^ 2 / (M * D.s) +
          2 * (341 * (1 + Real.log M) ^ 2 / (M * D.s)) +
          QuantitativeFollowup.vectorIntegratedSelfOverlapVariance (n := D.N)
            D.profile.val D.s D.β (SKUpper.oldTime D) (SKUpper.oldTimeBound D) := by
      linarith [htrace', hcov]
    _ = QuantitativeFollowup.vectorIntegratedSelfOverlapVariance (n := D.N)
          D.profile.val D.s D.β (SKUpper.oldTime D) (SKUpper.oldTimeBound D) +
          683 * (1 + Real.log M) ^ 2 / (M * D.s) := by ring

end
end
