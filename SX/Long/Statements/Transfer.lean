module
public import SX.Long.Statements.Cost
public import SX.Long.Statements.Fresh
public import SX.Long.Statements.Exterior
public import SX.Long.Statements.Spine
public import SX.Long.Statements.TaylorCubic

@[expose] public section

namespace SKSharp.Long

def PathLeavesStatement : Prop :=
  BudgetStatement ∧ PinLeavesStatement ∧ ProjectionLeavesStatement ∧ FreshLeavesStatement

def SpineLeavesStatement : Prop :=
  Spine.SharedLeavesStatement ∧ Spine.NamedStatement ∧ Spine.TraceStatement ∧
    Spine.CorrectionStatement ∧ Spine.MotionStatement ∧ Spine.IntegrateStatement ∧
    Spine.OrdersStatement ∧ Spine.TieStatement ∧ Spine.SubtractStatement

open Taylor in
def TaylorLeavesStatement : Prop :=
  (BaseStatement ∧ RegularStatement ∧ TraceStatement ∧ MomentsStatement ∧
    DoubleStrictStatement ∧ DoubleEnvelopeStatement) ∧
  ScaleStatement ∧ TailEnvelopeStatement ∧
  (CutStatement ∧ FourthStatement ∧ SingleStatement ∧ SiteStatement) ∧
  (ChildStatement ∧ ChildSquareStatement ∧ OddMomentStatement ∧ OddCoefficientStatement) ∧
  PanelsStatement ∧ AssignmentsStatement ∧ BirthsStatement ∧
  OddBranchStatement ∧ AncestorStatement ∧ CoefficientStatement ∧ PhysicalStatement ∧
  WeightStatement ∧ PointwiseStatement ∧ SlotsStatement ∧ CubicStatement

def CostLeavesStatement : Prop :=
  SpineLeavesStatement ∧ ExteriorPartsStatement ∧ TaylorLeavesStatement

def LongLeavesStatement : Prop := PathLeavesStatement ∧ CostLeavesStatement

def ConsumerTransferStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement →
    LongFreshStatement ∧ LongStatement

end SKSharp.Long
