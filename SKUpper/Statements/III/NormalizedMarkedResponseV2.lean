module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.CompensatedSourceIndependentNormalizerV2

@[expose] public section
namespace SKUpper

def NormalizedMarkedResponseV2Statement : Prop :=
  SourceRealizationStatement ∧
  CompensatedSourceLabelledRowLikelihoodStatement ∧
  CompensatedSourceVertexAtomChargesStatement ∧
  CompensatedSourceOldAndFreshAttachmentsStatement ∧
  CompensatedSourceIndependentNormalizerV2Statement ∧
  CompensatedSourcePrunedRecordLawStatement ∧
  CompensatedSourceMarkedLimitWithAtomsStatement ∧
  CompensatedSourceRepeatedSourceJetStatement

end SKUpper
