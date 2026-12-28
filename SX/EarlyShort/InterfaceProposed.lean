module
public import SX.EarlyShort.Statements.Recovery
public import SX.Final.Interface

@[expose] public section

namespace SKSharp

def EarlyShortProposedTransferStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement → JointErrorsStatement →
    ShortGeometryStatement → ESSummableStatement

end SKSharp
