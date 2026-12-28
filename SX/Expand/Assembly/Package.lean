module
public import SX.Expand.Statements.Package
public import SX.Expand.Assembly.Physical
public import SX.Expand.Assembly.Strict
public import SX.Expand.Assembly.Trace

@[expose] public section

namespace SKSharp

theorem expCore_of_parts (norm : NormalizeStatement) (inputs : ExpInputsStatement) :
    ExpCoreStatement := by
  obtain ⟨⟨coord,retime,many,perturb⟩,
    ⟨names,pair,data,split,transfer,weight,sum,side,star,project,center⟩,
    ⟨shape,window,affine,swap,liftRun⟩,merge,bound,scalar,physical⟩ := inputs
  have phys := expPhys_of_parts names pair data split transfer weight sum side star project center
  have strict := expStrictResult_of_parts norm names phys.1.2.1 expChartForks retime
    shape window affine swap liftRun
  have chart := expChart coord retime expChartForks
  have trace := expTrace_of_parts norm.1 chart (expDensity many perturb) names data shape
    merge bound scalar physical
  exact ⟨phys,strict,trace,chart,expStrictChart_of_parts shape names expChartForks⟩

theorem expExpand_of_core (core : ExpCoreStatement) : ExpandStatement := by
  obtain ⟨phys,strict,trace,_⟩ := core
  obtain ⟨a,b,h⟩ := expPhysSeeds phys
  exact expand_of_parts a b h strict.1 trace.2.2.2.2.2.2

theorem expTransfer_of_inputs (inputs : ExpInputsStatement) : ExpandTransferStatement :=
  fun norm => expExpand_of_core (expCore_of_parts norm inputs)

theorem expTransfer_of_leaves
    (c01 : ExpCoordinatesStatement) (c02 : ExpRetimeChartStatement)
    (c03 : ExpSupportManyStatement) (c04 : ExpPerturbStatement)
    (p01 : ExpPhysLabelsStatement) (p02 : ExpPhysNamedMarginalStatement)
    (p03 : ExpPhysJointDataStatement) (p04 : ExpPhysForkSplitStatement)
    (p05 : ExpPhysOverlapTransferStatement) (p06 : ExpPhysSideWeightStatement)
    (p07 : ExpPhysSideSumStatement) (p08 : ExpPhysOneSideStatement)
    (p09 : ExpPhysFourStarStatement) (p10 : ExpPhysClipProjectionStatement)
    (p11 : ExpPhysClipCenterStatement)
    (s01 : expStrictShapeStatement) (s02 : expStrictWindowStatement)
    (s03 : expStrictAffineStatement) (s04 : expStrictSwapStatement)
    (s05 : expStrictOffLiftStatement)
    (t01 : ExpMergeStatement) (t02 : ExpPanelBoundStatement)
    (t03 : ExpScalarLimitStatement) (t04 : ExpPhysicalLimitStatement) :
    ExpandTransferStatement :=
  expTransfer_of_inputs ⟨⟨c01,c02,c03,c04⟩,
    ⟨p01,p02,p03,p04,p05,p06,p07,p08,p09,p10,p11⟩,
    ⟨s01,s02,s03,s04,s05⟩,t01,t02,t03,t04⟩

end SKSharp
