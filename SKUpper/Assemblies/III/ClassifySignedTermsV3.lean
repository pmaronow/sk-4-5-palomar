module
public import SKUpper.Statements.III.ClassifySignedTermsV3

@[expose] public section
namespace SKUpper

theorem classifySignedTermsV3_of_deps :
    ClassifySignedTermsSignedClassPartitionStatement →
    ClassifySignedTermsOriginalAndThermalTermsV3Statement →
    ClassifySignedTermsDistinctCreationTermsV3Statement →
    ClassifySignedTermsFirstCrossingV3Statement →
    ClassifySignedTermsSecondCrossingV3Statement →
    ClassifySignedTermsFirstAppendPreimagesStatement →
    ClassifySignedTermsSecondAppendPreimagesStatement →
    ClassifySignedTermsFusionWeightDiscrepancyV3Statement →
    ClassifySignedTermsMatchedPhysicalReuseV3Statement →
    ClassifySignedTermsV3Statement :=
  fun a b c d e f g h i => ⟨a,b,c,d,e,f,g,h,i⟩

end SKUpper
