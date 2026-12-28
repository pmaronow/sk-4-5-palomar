module
public import SKUpper.Assemblies.III.RetainedStemNativeV3
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
public import SKUpper.W.K_III_4_stem_raw_integration_V2_eff8a90b45fe.Main

public section
namespace SKUpper

theorem retainedStemContinuationV3 : RetainedStemContinuationStatement :=
  retainedStemContinuation_of_nativeRawIntegration
    (W.K_III_4_stem_raw_integration_V2_eff8a90b45fe.main Marked.normalizedRowLawsV3.1
      Marked.rowPathCompositionV3 (Marked.pruning_of_rowKernel Marked.normalizedRowLawsV3.1)
      Marked.oldObservationLawV3)

end SKUpper
