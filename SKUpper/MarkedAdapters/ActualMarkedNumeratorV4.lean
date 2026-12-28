module
public import SKUpper.MarkedAdapters.ActualMarkedHeatV4
public import SKUpper.MarkedAdapters.FiniteRootPairPassV4

public section
namespace SKUpper.Marked

theorem normalizedMarkedResponse_and_comparison_from_numeratorV4
    (within : SourceUnnormalizedMomentHeatV2) :
    NormalizedMarkedResponseV2Statement ∧ ProtectedMixedComparisonStatement :=
  ⟨normalizedMarkedResponse_from_two_heatV4 sourceRootNormalizerHeatV4 within,
    protectedMixedComparison_from_two_heatV4 sourceRootNormalizerHeatV4 within⟩

theorem repeatedSourceJet_from_numeratorV4 (within : SourceUnnormalizedMomentHeatV2) :
    CompensatedSourceRepeatedSourceJetStatement :=
  repeatedSourceJet_from_heatV4 sourceRootNormalizerHeatV4 within

end SKUpper.Marked
