module
public import SKUpper.Statements.II.RestartInnovationConstantV3
public import SKUpper.Assemblies.II.RestartEventInnovationFromPhysicalTests
public import SKUpper.Assemblies.II.RestartInnovationFiniteEventV2
public import SKUpper.Assemblies.II.RestartStrictFutureRawPhysicalPairingsV4

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped NNReal ENNReal Topology

namespace SKUpper

theorem ElapsedExperiment.HasStrictFutureScore.mono_right {D : Trial} {Ω : Type}
    [MeasurableSpace Ω] {X : ElapsedExperiment D Ω} {a b c : Level}
    {E : Ω → Configuration D.N → Bool} {p : Level → Ω → ℝ} {ζ : Level → Ω → Field D.N}
    (h : X.HasStrictFutureScore a c E p ζ) (hbc : b ≤ c) :
    X.HasStrictFutureScore a b E p ζ := by
  obtain ⟨C, J, hC, hJ, hCurrent, hFuture, hScore⟩ := h
  have hele : elapsedMeasure a b ≤ elapsedMeasure a c :=
    Measure.map_mono
      (Measure.restrict_mono (Icc_subset_Icc_right (show (b : ℝ) ≤ (c : ℝ) from hbc)) le_rfl)
      continuous_projIcc.measurable
  exact ⟨C, J, hC, hJ, hCurrent, hFuture,
    hScore.filter_mono (ae_mono (Measure.prod_mono hele le_rfl))⟩

theorem restartInnovationConstantFiniteEventV2_of_v3
    (candidate : RestartInnovationConstantCandidateV3Statement)
    (square : RestartInnovationConstantSquareV3Statement)
    (mixed : RestartInnovationConstantTerminalMixedV3Statement) :
    MarkedLimitShiftedStartingStateStatement → RestartInnovationConstantFiniteEventV2Statement := by
  intro marked brownian D hN hρ hfinite Ω _ X a b hab hX selected
  have ha : a < 1 := hab.trans_le b.property.2
  obtain ⟨F, hF, hAdapted, hIncrements⟩ := brownian D hρ Ω X a hX
  have hB : RestartConstantEventBrownianOn X a F := ⟨hF, hAdapted, hIncrements⟩
  obtain ⟨p, ζ, hCandidate⟩ := candidate marked D hN hρ hfinite Ω X a ha hX selected F hB
  have hSquare := square marked D hN hρ hfinite Ω X a ha hX selected F p ζ hB hCandidate
  have hMixed := mixed marked D hN hρ hfinite Ω X a ha hX selected F p ζ hB hCandidate
  refine ⟨p, ζ, ?_, hCandidate.strictFuture.mono_right b.property.2⟩
  exact eventInnovation_of_physical_bracket_tests X a (fun _ => selected) p ζ F
    hF hCandidate.probability hCandidate.continuous hCandidate.event_memLp hCandidate.martingale
    hAdapted hIncrements hCandidate.predictable hCandidate.coefficient_memLp hSquare hMixed

theorem restartInnovationFiniteEventScore_of_constantV3
    (marked : MarkedLimitShiftedStartingStateStatement)
    (indep : RestartInnovationCompletedPastIndependenceV2Statement)
    (candidate : RestartInnovationConstantCandidateV3Statement)
    (square : RestartInnovationConstantSquareV3Statement)
    (mixed : RestartInnovationConstantTerminalMixedV3Statement) :
    RestartInnovationFiniteEventScoreStatement :=
  restartInnovationFiniteEventScoreV2_of_deps indep
    (restartInnovationConstantFiniteEventV2_of_v3 candidate square mixed marked)

theorem restartInnovationV6_of_deps :
    MarkedLimitStatement → RestartInnovationCompletedPastIndependenceV2Statement →
    RestartInnovationConstantCandidateV3Statement → RestartInnovationConstantSquareV3Statement →
    RestartInnovationConstantTerminalMixedV3Statement →
    (MarkedLimitStatement → RestartInnovationFiniteEventScoreStatement →
      RestartInnovationRestartLimitStatement) →
    (MarkedLimitStatement → RestartInnovationFiniteEventScoreStatement →
      RestartInnovationRestartLimitStatement → RestartPredictableCompensatorV2Statement) →
    RestartStrictFutureRawPhysicalPairingsV4Statement → RestartInnovationStatement := by
  intro marked independent candidate square mixed commonRestart compensate pairing
  exact restartInnovationV5_of_deps marked independent
    (restartInnovationConstantFiniteEventV2_of_v3 candidate square mixed) commonRestart compensate pairing

end SKUpper
