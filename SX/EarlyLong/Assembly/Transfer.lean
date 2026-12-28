module
public import SX.Final.Interface
public import SX.EarlyLong.Assembly.Geometry
public import SX.EarlyLong.Assembly.Pairing
public import SX.EarlyLong.Assembly.Variation
public import SX.EarlyLong.Assembly.Seed
public import SX.EarlyLong.Assembly.MixedCharts
public import SX.EarlyLong.Assembly.Cubic
public import SX.EarlyLong.Assembly.Mean

@[expose] public section
namespace SKSharp.EL

theorem earlyLongTransfer_of_leaves
    (hG01 : DefectScaleStatement)
    (hG02 : RowScalesStatement)
    (hG03 : OriginalStatement)
    (hG04 : TailStatement)
    (hG05 : CutoffStatement)
    (hG06 : GenerationStatement)
    (hP01 : PairingThermalStatement)
    (hP02 : PairingScoreStatement)
    (hP03 : PairingPrefixStatement)
    (hP04 : PairingScaleStatement)
    (hP05 : PairingDiagonalStatement)
    (hP06 : PairingVersionStatement)
    (hP07 : PairingSelectorStatement)
    (hP08 : PairingVariationStatement)
    (hV01 : VariationRowsStatement)
    (hV02 : VariationCoordinatesStatement)
    (hV03 : VariationCutStatement)
    (hV04 : VariationAmplitudeStatement)
    (hV05 : VariationMoveStatement)
    (hV06 : VariationEnergyStatement)
    (hV07 : VariationTerminalStatement)
    (hV08 : VariationWeightStatement)
    (hV09 : VariationScalarStatement)
    (hV10 : VariationSlotsStatement)
    (hV11 : VariationIntegralStatement)
    (hV12 : VariationSumStatement)
    (hS01 : SeedReadoutStatement)
    (hS02 : SeedExpansionStatement)
    (hS03 : SeedMaskStatement)
    (hS04 : SeedBinaryStatement)
    (hS05 : SeedTraceStatement)
    (hS06 : SeedPredictorStatement)
    (hS07 : SeedBandStatement)
    (hH01 : MixedSymbolicStatement)
    (hH02 : MixedSelectStatement)
    (hH03 : MixedRolesStatement)
    (hH04 : MixedPruneStatement)
    (hH05 : MixedPivotStatement)
    (hH06 : MixedBranchStatement)
    (hH07 : MixedLeavesStatement)
    (hC01 : CubicWidthStatement)
    (hC02 : CubicLowStatement)
    (hC03 : CubicMomentsStatement)
    (hC04 : CubicTapesStatement)
    (hC05 : CubicShapeStatement)
    (hC06 : CubicArityStatement)
    (hC07 : CubicSidesStatement)
    (hC08 : CubicMaskStatement)
    (hC09 : CubicOddStatement)
    (hC10 : CubicCutStatement)
    (hC11 : CubicCumulantStatement)
    (hC12 : CubicWeightsStatement)
    (hC13 : CubicHolderStatement)
    (hC14 : CubicMixedStatement)
    (hC15 : CubicPanelStatement)
    (hC16 : CubicPairStatement)
    (hC17 : CubicEnvelopeStatement)
    (hC18 : CubicIntegralStatement)
    (hC19 : CubicPoolStatement)
    (hC20 : CubicTaylorStatement)
    (hC21 : CubicRestorationStatement)
    (hC22 : CubicMeasStatement)
    (hC23 : CubicChargeStatement)
    (hC24 : CubicScaleStatement)
    (hM01 : MixedSplitStatement)
    (hM02 : MixedResidualStatement)
    (hM03 : MixedSliceStatement)
    (hM04 : MixedCrossStatement)
    (hM05 : MixedIntegrateStatement)
    (hM06 : MixedGateStatement)
    (hM07 : MixedPoolStatement)
    (hM08 : MixedSlotsStatement)
    (hM09 : MixedRegularStatement)
    (hM10 : MixedWeightStatement)
    (hM11 : MixedScalarStatement)
    (hM12 : MixedSingleStatement)
    (hM13 : MixedOuterStatement)
    (hM14 : MixedSumStatement)
    (hM15 : MixedArithmeticStatement)
    (hB01 : MeanBudgetStatement)
    : EarlyLongTransferStatement := by
  intro norm expand _ errors fresh
  have paths := path_of_leaves hP01 hP02 hP03 hP04 hP05 hP06 hP07 hP08
  have charts := charts_of_leaves hH01 hH02 hH03 hH04 hH05 hH06 hH07
  have primitive := primitive_of_leaves
    hV01 hV02 hV03 hV04 hV05 hV06 hV07 hV08 hV09 hV10 hV11 hV12
  have seed := seed_of_leaves expand errors hS01 hS02 hS03 hS04 hS05 hS06 hS07
  have mixed := mixed_of_leaves paths charts
    hM01 hM02 hM03 hM04 hM05 hM06 hM07 hM08 hM09 hM10 hM11 hM12 hM13 hM14 hM15
  have cubic := cubic_of_leaves expand errors
    hC01 hC02 hC03 hC04 hC05 hC06 hC07 hC08 hC09 hC10 hC11 hC12
    hC13 hC14 hC15 hC16 hC17 hC18 hC19 hC20 hC21 hC22 hC23 hC24
  have mean := mean_of_parts norm expand primitive seed mixed cubic hB01
  exact preparation_of_parts hG01 hG02 hG03 hG04 hG05 hG06 fresh mean

theorem earlyLong_of_transfer (el : EarlyLongTransferStatement)
    (norm : NormalizeStatement) (expand : ExpandStatement) (move : MoveStatement)
    (errors : JointErrorsStatement) (fresh : LongFreshStatement)
    (long : LongStatement) : EarlyLongStatement :=
  earlyLong_of_rows long (el norm expand move errors fresh)

end SKSharp.EL
