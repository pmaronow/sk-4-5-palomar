module
public import SX.Final.Interface
public import SX.Expand.Statements.Physical
public import SX.Expand.Statements.Strict
public import SX.Expand.Statements.Trace

@[expose] public section

namespace SKSharp

def ExpCoreStatement : Prop :=
  ExpPhysStatement ∧ expStrictResultStatement ∧ ExpTraceStatement ∧
    ExpChartStatement ∧ expStrictChartStatement

def ExpInputsStatement : Prop :=
  (ExpCoordinatesStatement ∧ ExpRetimeChartStatement ∧ ExpSupportManyStatement ∧
    ExpPerturbStatement) ∧
  (ExpPhysLabelsStatement ∧ ExpPhysNamedMarginalStatement ∧ ExpPhysJointDataStatement ∧
    ExpPhysForkSplitStatement ∧ ExpPhysOverlapTransferStatement ∧ ExpPhysSideWeightStatement ∧
    ExpPhysSideSumStatement ∧ ExpPhysOneSideStatement ∧ ExpPhysFourStarStatement ∧
    ExpPhysClipProjectionStatement ∧ ExpPhysClipCenterStatement) ∧
  (expStrictShapeStatement ∧ expStrictWindowStatement ∧ expStrictAffineStatement ∧
    expStrictSwapStatement ∧ expStrictOffLiftStatement) ∧
  (ExpMergeStatement ∧ ExpPanelBoundStatement ∧ ExpScalarLimitStatement ∧
    ExpPhysicalLimitStatement)

end SKSharp
