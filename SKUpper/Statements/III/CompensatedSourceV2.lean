module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.CompensatedSourceIndependentNormalizerV2

@[expose] public section
namespace SKUpper

def CompensatedSourceV2Statement : Prop :=
  SourceRealizationStatement ∧
  CompensatedSourceLabelledRowLikelihoodStatement ∧
  CompensatedSourceVertexAtomChargesStatement ∧
  CompensatedSourceIncidentBondHeatStatement ∧
  CompensatedSourceCompensatingFieldHeatStatement ∧
  CompensatedSourceOldAndFreshAttachmentsStatement ∧
  CompensatedSourceStrictFutureAttachmentsStatement ∧
  CompensatedSourceIndependentNormalizerV2Statement ∧
  CompensatedSourcePrunedRecordLawStatement ∧
  CompensatedSourceMarkedLimitWithAtomsStatement ∧
  CompensatedSourceRepeatedSourceJetStatement ∧
  CompensatedSourcePositiveTreeComparisonStatement

end SKUpper
