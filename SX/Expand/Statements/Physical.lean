module
public import SX.Expand.Statements.PhysicalClip
public import SX.Expand.Statements.PhysicalProduct

@[expose] public section

namespace SKSharp

def ExpPhysStatement : Prop :=
  ExpPhysBaseStatement ∧ ExpPhysClipStatement ∧ ExpPhysSpineStatement ∧ ExpPhysVersionStatement

def ExpPhysSeedsStatement : Prop :=
  MeanSeedStatement ∧ ClipSeedStatement ∧ SpineReadoutStatement

end SKSharp
