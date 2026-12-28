module
public import SX.Final.Interface
public import SX.Move.Statements.Stamps
public import SX.Move.Statements.Seeds
public import SX.Move.Statements.Delete

@[expose] public section

namespace SKSharp

def MoveCorePartsStatement : Prop :=
  MoveStrictPartsStatement ∧ MoveOrdersPartsStatement ∧ MoveStampsPartsStatement ∧
    MoveGeometryPartsStatement ∧ MoveLinkPartsStatement

def MoveCoreStatement : Prop :=
  MoveUniformStatement ∧ MoveLabelsStatement ∧ MoveLinkedStatement ∧ MoveChildIgnoreStatement

def MoveBlueprintStatement : Prop :=
  MoveCorePartsStatement ∧ MoveCenterPartsStatement ∧ MovePoolPartsStatement ∧
    MoveDeletePartsStatement ∧ MoveClipTransportStatement

def MoveHandoffStatement : Prop :=
  MoveCoreStatement ∧ MovePoolStatement ∧ MoveCenterStatement ∧ MoveDeleteStatement ∧
    MoveSeedStatement

def MoveHandoffTransferStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveHandoffStatement

def MoveAssemblyStatement : Prop :=
  MoveBlueprintStatement → MoveTransferStatement ∧ MoveHandoffTransferStatement

end SKSharp
