module
public import SKUpper.MarkedAdapters.SourceNormalizerAssemblyV2
public import SKUpper.Statements.III.NormalizedMarkedResponseV2

public section
namespace SKUpper

theorem compensatedSourceIndependentNormalizerV2_of_heat
    (normalization : RawNormalizationStatement) (rows : Marked.TrialRowsAdmissibleStatement)
    (meets : SameOriginalTerminalStatement) (marginal : OriginalMarginalStatement)
    (rootHeat : Marked.SourceRootNormalizerHeatV2)
    (momentHeat : Marked.SourceUnnormalizedMomentHeatV2) :
    CompensatedSourceIndependentNormalizerV2Statement :=
  Marked.independentNormalizerV2_of_rawDerivative
    (Marked.rawDerivativeV2_of_unnormalizedHeat normalization rootHeat momentHeat)
    normalization rows meets marginal

theorem compensatedSourceRepeatedSourceJet_of_heat
    (normalization : RawNormalizationStatement)
    (rootHeat : Marked.SourceRootNormalizerHeatV2)
    (momentHeat : Marked.SourceUnnormalizedMomentHeatV2) :
    CompensatedSourceRepeatedSourceJetStatement :=
  Marked.repeatedSourceJetV2_of_rawDerivative
    (Marked.rawDerivativeV2_of_unnormalizedHeat normalization rootHeat momentHeat) normalization

theorem normalizedMarkedResponseV2_of_parts :
    SourceRealizationStatement → CompensatedSourceLabelledRowLikelihoodStatement →
    CompensatedSourceVertexAtomChargesStatement → CompensatedSourceOldAndFreshAttachmentsStatement →
    CompensatedSourceIndependentNormalizerV2Statement → CompensatedSourcePrunedRecordLawStatement →
    CompensatedSourceMarkedLimitWithAtomsStatement → CompensatedSourceRepeatedSourceJetStatement →
    NormalizedMarkedResponseV2Statement :=
  fun realize likelihood charges attachments normalizer pruning limits jets =>
    ⟨realize, likelihood, charges, attachments, normalizer, pruning, limits, jets⟩

end SKUpper
