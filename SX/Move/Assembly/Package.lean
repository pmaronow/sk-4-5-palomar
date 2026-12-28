module
public import SX.Move.Statements.Package
public import SX.Move.Assembly.Strict
public import SX.Move.Assembly.Orders
public import SX.Move.Assembly.Stamps
public import SX.Move.Assembly.Pool
public import SX.Move.Assembly.Center
public import SX.Move.Assembly.Delete
public import SX.Move.Assembly.Seeds

public section

namespace SKSharp

theorem moveCore_of_parts (h : MoveCorePartsStatement) (he : OrderedTraceStatement) :
    MoveCoreStatement := by
  obtain ⟨hs,ho,ht,⟨stage,names,tree,pass,curve⟩,send,cont,rename⟩ := h
  obtain ⟨labels,split⟩ := moveStrict_of_parts hs
  have orders := mixedOrders_of_parts split ho
  have interior := moveInterior_of_parts split names tree curve
  have path := movePath_of_parts (moveDense_of_trace he) (moveStamp_of_parts ht) stage interior pass
  have weak := moveWeak_of_parts path stage names tree labels
  have ignore := moveChildIgnore send moveAugmentTest
  have align := moveAlign_of_parts send rename names tree ho.1
  have linked := moveLinked_of_parts path align ignore (moveBottomContinuous_of_parts stage cont)
    moveSecant
  exact ⟨⟨moveTemperature,split,orders,moveSlope_of_linked linked,weak⟩,labels,linked,ignore⟩

theorem moveTransfer_of_parts (h : MoveCorePartsStatement) : MoveTransferStatement := by
  intro _ he
  obtain ⟨_,split,orders,slope,weak⟩ := (moveCore_of_parts h he.2.2.2.2).1
  exact move_of_parts split orders slope weak

theorem moveHandoff_of_parts (h : MoveBlueprintStatement) : MoveHandoffTransferStatement := by
  intro _ he
  obtain ⟨core,center,pool,del,transport⟩ := h
  have trace := he.2.2.2.2
  have hc := moveCore_of_parts core trace
  have names := core.2.2.2.1.2.1
  have tree := core.2.2.2.1.2.2.1
  have cent := moveCenter_of_parts he names hc.2.2.2 center
  have four := moveFourErrors_of_parts hc.1.2.2.1 tree names
  have account := moveAccount_of_parts four movePoolAlgebra pool.1
  have avg := moveAverageLinear_of_parts hc.2.1 names
  have shift := moveCenteredOff_of_charge pool.2 tree names
  have linear := moveLinearRead_of_parts avg shift (moveDense_of_trace trace) tree names
  have hp := movePool_of_parts trace hc.2.2.1 account linear
  have hs := moveSeed_of_parts he.2.1 transport cent.1 (moveSeedEval_of_parts hp cent.2.1)
  exact ⟨hc,hp,cent,moveDelete_of_parts del,hs⟩

theorem moveAssembly : MoveAssemblyStatement :=
  fun h => ⟨moveTransfer_of_parts h.1,moveHandoff_of_parts h⟩

theorem moveAssembly_of_children
    (o1 : MoveAugmentLabelsStatement) (o2 : MoveAugmentWindowStatement)
    (s1 : MoveRunNamesStatement) (s2 : MovePhysicalNamesStatement)
    (s3 : MoveScalarNamesStatement) (s4 : MovePhysicalChartStatement)
    (s5 : MoveScalarChartStatement) (s6 : MoveOffBottomStatement)
    (s7 : MoveDerivativeIntegralStatement) (s8 : MoveSecondBottomStatement)
    (t1 : MoveStampMaskStatement) (t2 : MoveStampPointStatement)
    (t3 : MoveStampLinearStatement) (t4 : MoveStampFiniteStatement)
    (t5 : MoveStampFrameStatement) (t6 : MoveStampChargeStatement)
    (t7 : MoveStampChargeLinearStatement) (t8 : MoveStampPhysicalStatement)
    (g1 : MoveStageStatement) (g2 : MoveNamesStatement) (g3 : MoveStrictTreeStatement)
    (g4 : MovePassStatement) (g5 : MoveOpenCurveStatement)
    (l1 : MoveSendStatement) (l2 : MoveChildContinuousStatement) (l3 : MoveOldRenameStatement)
    (c1 : MoveCenterTrimStatement) (c2 : MoveCenterForwardStatement) (c3 : MoveCenterLinearStatement)
    (p1 : MoveExternalStatement) (p2 : MoveCenteredChargeStatement)
    (d1 : MoveGuardStatement) (d2 : MovePayloadStatement) (q1 : MoveClipTransportStatement) :
    MoveTransferStatement ∧ MoveHandoffTransferStatement :=
  moveAssembly ⟨⟨⟨s1,s2,s3,s4,s5,s6,s7,s8⟩,⟨o1,o2⟩,⟨t1,t2,t3,t4,t5,t6,t7,t8⟩,
    ⟨g1,g2,g3,g4,g5⟩,l1,l2,l3⟩,⟨c1,c2,c3⟩,⟨p1,p2⟩,⟨d1,d2⟩,q1⟩

end SKSharp
