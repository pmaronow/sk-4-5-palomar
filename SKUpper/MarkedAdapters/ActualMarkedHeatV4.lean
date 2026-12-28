module
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
public import SKUpper.MarkedAdapters.AttachmentRankIntake
public import SKUpper.Marked.GenealogySourceSections
public import SKUpper.Assemblies.III.CompensatedSourceHeatV2
public import SKUpper.W.K_III_1_2_7ad6b40339dc.Main
public import SKUpper.W.K_III_1_9_12556cecc4cc.Main
import SKUpper.Joint.ContractedMeets

public section
namespace SKUpper.Marked

theorem realizedRankFamilyV4 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) :
    ∃ A : SourceChoices D, RealizedSourceChoices D A ∧ ∀ (k : ℕ) (H : HistoryTree k), 0 < k →
      ∀ ζ color P, RankedSourceSections D H.skeleton (rankedSourceTests D (A k H) ζ color P) := by
  obtain ⟨A,hA⟩ := compensatedSourceOldAndFreshAttachments_of_deps.2 D K tag domain
  refine ⟨A,hA,?_⟩
  intro k H hk ζ color P
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (hA k H hk).2 ζ color P
  exact ⟨fun i => (h₁ i).aestronglyMeasurable,h₂.aestronglyMeasurable,h₃.aestronglyMeasurable,
    h₄.aestronglyMeasurable,h₅.aestronglyMeasurable⟩

theorem chosenSourceCharts_from_slopesV4 (slopes : SourceSlopesStatement) : ChosenSourceChartsStatement := by
  intro D K tag domain
  obtain ⟨A,hA,rank⟩ := realizedRankFamilyV4 D K tag domain
  refine ⟨A,fun k H hk => ⟨(hA k H hk).1,rank k H hk⟩,?_⟩
  intro Z ζ moves len
  have zero (ξ : SourceParameters) := measurable_protectedJet_nil A Z ξ
    ((physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 ξ)
  cases moves with
  | nil => exact zero ζ
  | cons c rest =>
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    exact protectedOneMove_measurable K tag domain A hA slopes Z zero ζ c

theorem protectedMixedComparisonV4 (heat : CompensatedSourceRepeatedSourceJetStatement) :
    ProtectedMixedComparisonStatement :=
  protectedComparisonV3 trialVarianceTransportV4 sourceRealizationV2 heat

theorem protectedMixedComparison_from_two_heatV4
    (root : SourceRootNormalizerHeatV2) (numerator : SourceUnnormalizedMomentHeatV2) :
    ProtectedMixedComparisonStatement :=
  protectedMixedComparisonV4 (repeatedSourceJet_from_heatV4 root numerator)

theorem normalizedMarkedResponse_from_two_heatV4
    (root : SourceRootNormalizerHeatV2) (numerator : SourceUnnormalizedMomentHeatV2) :
    NormalizedMarkedResponseV2Statement :=
  normalizedMarkedResponseV2_of_parts sourceRealizationV2 labelledRowLikelihoodV4
    compensatedSourceVertexAtomCharges_of_deps compensatedSourceOldAndFreshAttachments_of_deps
    (compensatedSourceIndependentNormalizerV2_of_heat rawNormalizationV4 physicalTrialRowsV4
      sameOriginalTerminal_of_contraction originalMarginalV4 root numerator)
    compensatedSourcePrunedRecordV3 compensatedSourceMarkedLimitWithAtoms_of_deps
    (repeatedSourceJet_from_heatV4 root numerator)

theorem normalizedMarkedResponse_and_comparison_from_finiteProfilesV4
    (reg : FiniteProfileRegularityV3) (bd : FiniteProfileScoreBoundV3)
    (root : RootRetainedPairScoreV3) (within : NumeratorRetainedFiveScoresV3) :
    NormalizedMarkedResponseV2Statement ∧ ProtectedMixedComparisonStatement := by
  obtain ⟨rootH,withinH⟩ := sourceHeatFromFiniteProfilesV4 reg bd root within
  exact ⟨normalizedMarkedResponse_from_two_heatV4 rootH withinH,
    protectedMixedComparison_from_two_heatV4 rootH withinH⟩

end SKUpper.Marked
