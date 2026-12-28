module
public import SKUpper.Assemblies.III.RetainedStemLawV2
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
public import SKUpper.Proofs.III.RetainedStemRestartIdentificationV2
public import SKUpper.Proofs.III.RetainedStemRestartContinuityV2

public section
namespace SKUpper

theorem retainedStemRestartIdentificationV2 : RetainedStemRestartIdentificationV2Statement :=
  retainedStemRestartIdentificationV2_of_deps
    (Marked.physicalNormalizationV3 Marked.trialVarianceTransportV4).1
    Marked.normalizedRowLawsV3.1

theorem retainedStemContinuation_of_nativeRawIntegration
    (raw : RetainedStemRawIntegrationV2Statement) : RetainedStemContinuationStatement :=
  retainedStemContinuation_of_rawIntegration retainedStemRestartIdentificationV2
    retainedStemRestartContinuityV2 raw

end SKUpper
