module
public import SX.Final.Interface
public import SX.Lower.Statements.Rows
public import SX.Lower.Statements.Growth
public import SX.Lower.Statements.Off
public import SX.Lower.Statements.Secant
public import SX.Lower.Statements.MeanOff
public import SX.Lower.Statements.Cubic
public import SX.Lower.Statements.Prescribed
public import SX.Lower.Statements.Current
public import SX.Lower.Statements.Mixed

@[expose] public section
namespace SKSharp.Low

def CavityTransferStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement → LowerCavityStatement

end SKSharp.Low
