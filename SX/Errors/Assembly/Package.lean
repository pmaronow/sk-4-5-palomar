module
public import SX.Errors.Statements.Package
public import SX.Errors.Assembly.Growth
public import SX.Errors.Assembly.Products
public import SX.Errors.Assembly.Restoration
public import SX.Errors.Assembly.Slots
public import SX.Errors.Assembly.SlotsThermal
public import SX.Errors.Assembly.Pairing
public import SX.Errors.Assembly.Readout

public section
namespace SKSharp

theorem errFork_of_leaves
    (a1 : ErrReflectionStatement) (a2 : ErrSpatialStatement)
    (a3 : ErrOddTransportStatement) (a4 : ErrFieldMomentStatement) : ErrOddForkStatement :=
  errFork_of_parts (errSlope_of_parts (errZero_of_reflection a1) a2) a3 a4

theorem errGate_of_children (odd : ErrOddForkStatement) (a5 : ErrConnectedArithmeticStatement)
    (b2 : ErrInsideSupportStatement) (b3 : ErrBirthStatement)
    (c3 : ErrSubtractStatement) (c4 : ErrActiveStatement) (c5 : ErrSpineEraseStatement)
    (c6 : ErrBinaryStatement) (c7 : ErrSpeedCapStatement) : ErrGateStatement :=
  errGate_of_parts (errLocalize_of_subtract c3)
    (errRootRun_of_step (errRootStep_of_parts (errInside_of_support b2) b3))
    (errPayoff_of_parts c4 (errCoefficient_of_parts
      (errBinaryPrice_of_parts c5 c6 (errConnected_of_parts odd a5)) c7) errPhysical)

theorem errPrice_of_children (gate : ErrGateStatement) (b1 : ErrWeightsStatement)
    (c1 : ErrClocksStatement) (c2 : ErrNamesStatement) (h1 : ErrPathIntegrableStatement)
    (h2 : ErrPrefactorStatement) (h3 : ErrPoolStatement) : ErrRowPriceStatement :=
  let path := errPath_of_integrable h1
  errRowPrice_of_parts (errFrame_of_parts c1 c2 b1) path
    (errOnePair_of_parts path errScalarRun gate h2) h3

theorem errTransfer_of_parts (g : JointGrowthStatement) (p : JointProductStatement)
    (s : JointSlotsStatement) (c : ErrCurrentTestStatement) (r : ResidualPairingStatement) :
    ErrorsTransferStatement :=
  fun _ _ _ => errors_of_parts g p s c.1 c.2 r

theorem errTransfer_of_leaves
    (g1 : ErrGrowthCountStatement) (g2 : ErrGrowthPartitionStatement)
    (g3 : ErrGrowthRetentionStatement) (g4 : ErrGrowthMarkStatement)
    (g5 : ErrGrowthEnvelopeStatement) (g6 : ErrGrowthSumStatement)
    (p1 : ErrProductPointwiseStatement) (p2 : ErrProductEnvelopeStatement)
    (p3 : ErrProductArithmeticStatement) (p4 : ErrProductDominationStatement)
    (s1 : SlotsCombLabelsStatement) (s2 : SlotsCombLocateStatement) (s3 : SlotsJointNamesStatement)
    (r1 : ErrRootDominationStatement) (r2 : ErrRootProductStatement)
    (a1 : ErrReflectionStatement) (a2 : ErrSpatialStatement) (a3 : ErrOddTransportStatement)
    (a4 : ErrFieldMomentStatement) (a5 : ErrConnectedArithmeticStatement)
    (b1 : ErrWeightsStatement) (b2 : ErrInsideSupportStatement) (b3 : ErrBirthStatement)
    (c1 : ErrClocksStatement) (c2 : ErrNamesStatement) (c3 : ErrSubtractStatement)
    (c4 : ErrActiveStatement) (c5 : ErrSpineEraseStatement) (c6 : ErrBinaryStatement)
    (c7 : ErrSpeedCapStatement) (h1 : ErrPathIntegrableStatement)
    (h2 : ErrPrefactorStatement) (h3 : ErrPoolStatement) : ErrorsTransferStatement :=
  let gate := errGate_of_children (errFork_of_leaves a1 a2 a3 a4) a5 b2 b3 c3 c4 c5 c6 c7
  let row := errPrice_of_children gate b1 c1 c2 h1 h2 h3
  errTransfer_of_parts (errGrowth_of_parts g1 g2 g3 g4 g5 g6)
    (errProducts_of_parts p1 p2 p3 p4) (errSlots_of_parts s1 s2 s3)
    (errCurrentTest_of_both (errBoth_of_row row)) (errPairing_of_parts r1 r2)

theorem errSupplement_of_parts (prod : ErrProductsDecisionStatement)
    (restore : ErrRestorationTestStatement) (comb : SlotsCombStatement)
    (names : SlotsJointNamesStatement) (rename : SlotsRenameStatement)
    (signed : SlotsSignedWordStatement) (short : SlotsShortWordStatement)
    (fresh : ErrFreshTestStatement) (row : ErrRowPriceStatement) (trace : ErrTraceTestStatement) :
    ErrSupplementStatement :=
  let aug := errSlotsAugment_of_parts comb names rename
  let parity := errAllParity_of_both (errBoth_of_row row)
  ⟨errGrowthOffset,prod,restore,aug,
   errSlotsTiedSeed_of_parts (errSlotsJointList_of_parts comb names) aug,
   signed,short,errRepeated,fresh,row,parity,trace,errOrderedPrice_of_parts parity trace⟩

theorem errPackage_of_leaves
    (g1 : ErrGrowthCountStatement) (g2 : ErrGrowthPartitionStatement)
    (g3 : ErrGrowthRetentionStatement) (g4 : ErrGrowthMarkStatement)
    (g5 : ErrGrowthEnvelopeStatement) (g6 : ErrGrowthSumStatement)
    (p1 : ErrProductPointwiseStatement) (p2 : ErrProductEnvelopeStatement)
    (p3 : ErrProductArithmeticStatement) (p4 : ErrProductDominationStatement)
    (s1 : SlotsCombLabelsStatement) (s2 : SlotsCombLocateStatement) (s3 : SlotsJointNamesStatement)
    (r1 : ErrRootDominationStatement) (r2 : ErrRootProductStatement)
    (a1 : ErrReflectionStatement) (a2 : ErrSpatialStatement) (a3 : ErrOddTransportStatement)
    (a4 : ErrFieldMomentStatement) (a5 : ErrConnectedArithmeticStatement)
    (b1 : ErrWeightsStatement) (b2 : ErrInsideSupportStatement) (b3 : ErrBirthStatement)
    (c1 : ErrClocksStatement) (c2 : ErrNamesStatement) (c3 : ErrSubtractStatement)
    (c4 : ErrActiveStatement) (c5 : ErrSpineEraseStatement) (c6 : ErrBinaryStatement)
    (c7 : ErrSpeedCapStatement) (h1 : ErrPathIntegrableStatement)
    (h2 : ErrPrefactorStatement) (h3 : ErrPoolStatement)
    (p5 : ErrProductRestrictionStatement) (p6 : ErrProductRecurrenceStatement)
    (p7 : ErrProductBlockSumStatement) (p8 : ErrProductSumSquaresStatement)
    (d1 : ErrMonomialStatement) (d2 : ErrSiteSplitStatement) (s4 : SlotsRenameStatement)
    (s5 : SlotsInnerStatement) (s6 : SlotsBandDegreeStatement) (s7 : SlotsShortPreparedStatement)
    (a6 : ErrFreshParityStatement) (t1 : ErrTraceOrderStatement) (t2 : ErrTraceNamesStatement)
    (t3 : ErrTraceShapeStatement) (t4 : ErrTraceMeasureStatement) (t5 : ErrTraceDrawStatement)
    (t6 : ErrTraceVarianceStatement) : ErrPackageStatement :=
  let odd := errFork_of_leaves a1 a2 a3 a4
  let gate := errGate_of_children odd a5 b2 b3 c3 c4 c5 c6 c7
  let row := errPrice_of_children gate b1 c1 c2 h1 h2 h3
  ⟨errTransfer_of_leaves g1 g2 g3 g4 g5 g6 p1 p2 p3 p4 s1 s2 s3 r1 r2
     a1 a2 a3 a4 a5 b1 b2 b3 c1 c2 c3 c4 c5 c6 c7 h1 h2 h3,
   errSupplement_of_parts (errProductsDecision_of_parts p1 p2 p3 p4 p5 p6 p7 p8)
     (errRestoration_of_parts d1 d2 p5)
     (errSlotsComb_of_parts s1 s2 (errSlotsDirect_of_placement errSlotsPlacement)) s3 s4
     (errSlotsSignedWord_of_word (errSlotsWord_of_inner s5))
     (errSlotsShortWord_of_leaves s5 s6 s7) (errFresh_of_parts odd a6) row
     (errTrace_of_parts s1 s3 t1 t2 t3 t4 t5 t6)⟩

end SKSharp
