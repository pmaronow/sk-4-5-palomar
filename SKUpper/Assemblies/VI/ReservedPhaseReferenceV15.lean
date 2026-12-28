module
public import SKUpper.Assemblies.VI.ReservedStrictClassNormalizationV15
public import SKUpper.Assemblies.VI.ReservedConnectedPaddingMarkedV15
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3

public section
namespace SKUpper

theorem reservedStrictClassTransportSpanV14_of_nativePaddingV15 :
    ReservedStrictClassTransportSpanV14Statement :=
  reservedStrictClassTransportSpanV14_of_singlePaddingV15
    (fun A B a lo hi pre names strict c prior next =>
      ⟨reservedInvertibleConnectedSinglePaddingV15 A B a lo hi pre names strict c prior next⟩)

theorem reservedReplacementReferenceDifferenceV4_of_deps :
    SourceRealizationStatement → RowKernelStatement → RowPathCompositionStatement →
      RowSemigroupStatement → ReservedReplacementReferenceDifferenceV4Statement :=
  fun _ _ _ _ => reservedReplacementReferenceDifferenceV4_of_strictSpanV13
    (reservedReplacementStrictSpanV13_of_classSpanV14 reservedStrictClassTransportSpanV14_of_nativePaddingV15)
    Marked.trialVarianceTransportV4 Marked.matchLabelledAncestorLevelsV3

theorem reservedClassReadoutChoiceAgreementV5_of_nativePaddingV15 :
    ReservedClassReadoutChoiceAgreementV5Statement :=
  reservedClassReadoutChoiceAgreementV5_of_classSpanV14
    reservedStrictClassTransportSpanV14_of_nativePaddingV15
    Marked.trialVarianceTransportV4 Marked.matchLabelledAncestorLevelsV3

end SKUpper
