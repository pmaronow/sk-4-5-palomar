module
public import SKUpper.Route.TaylorSplitExteriorProtected
public import SKUpper.Route.TaylorQuadraticExterior
public import SKUpper.Assemblies.III.TaylorEndpointRankChartsV2

@[expose] public section
noncomputable section
namespace SKUpper.Route

theorem thirdEndpoints_from_nativeRestoration
    (restoration : RestorationSlopeExterior.NativeIntegralMeasurableStatement) :
    TaylorThirdEndpointSectionsV2Statement := by
  intro D K trial dom tag j d π priced full
  exact ⟨TaylorSplitExterior.originalSplit_on_taylorDomain dom priced [0,0,0] 1 full,
    TaylorSplitExterior.originalSplit_on_taylorDomain dom priced [0,1,1] 1 full,
    RestorationSlopeExterior.slope_on_taylorDomain restoration dom priced 1 full⟩

theorem restoredEndpoints_from_nativeRestoration
    (restoration : RestorationSlopeExterior.NativeIntegralMeasurableStatement) :
    TaylorRestoredEndpointSectionsV2Statement :=
  restoredTaylorEndpoint_from_cubicSections (thirdEndpoints_from_nativeRestoration restoration)

theorem positiveTaylorPrices_from_nativeRestoration
    (root : CommonRootWidthStatement) (cubes : IntegratedCubeStatement)
    (fourths : IntegratedFourthFullStatement) (slope : PenalizedSlopeStatement)
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (corners : ActiveRowCornersStatement) (restoration : RestorationSlopeExterior.NativeIntegralMeasurableStatement)
    (third : TaylorThirdNativeCellsV2Statement)
    (pure : TaylorFourthPureNativeCellsV2Statement) (mixed : TaylorFourthMixedNativeCellsV2Statement)
    (quad : TaylorFourthQuadraticRestorationNativeCellsV2Statement)
    (cubic : TaylorFourthCubicRestorationNativeCellsV2Statement) :
    PositiveTaylorPricePositiveThirdMomentStatement ∧ PositiveTaylorPricePositiveFourthMomentStatement := by
  have fourth (kind : Fin 4) : TaylorFourthNativeCellsV2Statement kind := by
    fin_cases kind
    · exact pure
    · exact mixed
    · exact quad
    · exact cubic
  exact ⟨positiveTaylorPriceThird_of_occurrence_envelope root cubes fourths slope
      (taylorThirdOccurrenceEnvelope_of_nativeCellsV2 root cubes fourths slope third
        (thirdEndpoints_from_nativeRestoration restoration)),
    positiveTaylorPriceFourth_of_occurrence_envelope root cubes fourths slope
      (taylorFourthOccurrenceEnvelope_of_derivativesV2 appends jets normal corners
        (restoredEndpoints_from_nativeRestoration restoration)
        (taylorFourthDerivativeOccurrences_of_nativeCellsV2 fourth slope))⟩

end SKUpper.Route
