module
public import SKUpper.Statements.III.ClassifySignedTermsParts

@[expose] public section
namespace SKUpper

def ClassifySignedTermsStatement : Prop :=
  ClassifySignedTermsSignedClassPartitionStatement ∧
  ClassifySignedTermsOriginalAndThermalTermsStatement ∧
  ClassifySignedTermsDistinctCreationTermsStatement ∧
  ClassifySignedTermsFirstCrossingStatement ∧
  ClassifySignedTermsSecondCrossingStatement ∧
  ClassifySignedTermsFirstAppendPreimagesStatement ∧
  ClassifySignedTermsSecondAppendPreimagesStatement ∧
  ClassifySignedTermsFusionWeightDiscrepancyStatement ∧
  ClassifySignedTermsMatchedPhysicalReuseStatement

end SKUpper
