module
public import SKUpper.Statements.III.CompensatedSourceParts

@[expose] public section
namespace SKUpper

def NormalizedMarkedResponseStatement : Prop :=
  CompensatedSourceLabelledRowLikelihoodStatement ∧
  CompensatedSourceVertexAtomChargesStatement ∧
  CompensatedSourceOldAndFreshAttachmentsStatement ∧
  CompensatedSourceIndependentNormalizerStatement ∧
  CompensatedSourcePrunedRecordLawStatement ∧
  CompensatedSourceMarkedLimitWithAtomsStatement ∧
  CompensatedSourceRepeatedSourceJetStatement

end SKUpper
