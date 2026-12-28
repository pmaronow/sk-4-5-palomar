module
public import SX.Expand.Statements.Physical
public import SX.Expand.Assembly.PhysicalBase
public import SX.Expand.Assembly.PhysicalSpine
public import SX.Expand.Assembly.PhysicalProduct
public import SX.Expand.Assembly.PhysicalClip

@[expose] public section

namespace SKSharp

theorem expPhys_of_parts
    (names : ExpPhysLabelsStatement)
    (pair : ExpPhysNamedMarginalStatement)
    (data : ExpPhysJointDataStatement)
    (split : ExpPhysForkSplitStatement)
    (transfer : ExpPhysOverlapTransferStatement)
    (weight : ExpPhysSideWeightStatement)
    (sum : ExpPhysSideSumStatement)
    (side : ExpPhysOneSideStatement)
    (star : ExpPhysFourStarStatement)
    (projection : ExpPhysClipProjectionStatement)
    (center : ExpPhysClipCenterStatement) : ExpPhysStatement :=
  ⟨expPhysBase_of_parts names pair,
    expPhysClip_of_parts split transfer side star projection center,
    expPhysSpine_of_parts names data split transfer,
    expPhysVersion_of_parts names weight sum⟩

theorem expPhysSeeds (h : ExpPhysStatement) : ExpPhysSeedsStatement :=
  ⟨h.1.2.2,h.2.1.2,h.2.2.1.2.1⟩

end SKSharp
