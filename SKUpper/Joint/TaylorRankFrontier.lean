module
public import SKUpper.Assemblies.III.TaylorEndpointRankChartsV2

@[expose] public section

namespace SKUpper

theorem taylorThirdEndpointSections_of_rankChartsV2 :
    TaylorEndpointRankChartsV2Statement → TaylorThirdEndpointSectionsV2Statement :=
  fun charts => (taylorEndpointSections_of_rankChartsV2 charts).1

theorem taylorRestoredEndpointSections_of_rankChartsV2 :
    TaylorEndpointRankChartsV2Statement → TaylorRestoredEndpointSectionsV2Statement :=
  fun charts => (taylorEndpointSections_of_rankChartsV2 charts).2

theorem taylorFourthDerivativeOccurrences_of_fourNativeCellsV2 :
    TaylorFourthPureNativeCellsV2Statement → TaylorFourthMixedNativeCellsV2Statement →
    TaylorFourthQuadraticRestorationNativeCellsV2Statement →
    TaylorFourthCubicRestorationNativeCellsV2Statement → PenalizedSlopeStatement →
    TaylorFourthDerivativeOccurrencesV2Statement := by
  intro pure mixed quadratic cubic slope
  have charts (kind : Fin 4) : TaylorFourthNativeCellsV2Statement kind := by
    fin_cases kind
    · exact pure
    · exact mixed
    · exact quadratic
    · exact cubic
  exact taylorFourthDerivativeOccurrences_of_nativeCellsV2 charts slope

end SKUpper
