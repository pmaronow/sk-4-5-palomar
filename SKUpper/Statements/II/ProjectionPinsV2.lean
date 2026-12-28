module

public import SKUpper.Statements.II.MovingProjection
public import SKUpper.Statements.II.SingleProjectionRanks
public import SKUpper.Statements.II.RankCoefficientExpansionV2
public import SKUpper.Statements.II.UnaryPin
public import SKUpper.Statements.II.LocalizedPin
public import SKPortable.ConditionalFubini

@[expose] public section

namespace SKUpper

def MovingProjectionV2Statement : Prop :=
  UnaryPinStatement → LocalizedPinStatement → DepartureProjectionV2Statement →
  MovingProjectionStatement

def SingleProjectionRanksV2Statement : Prop :=
  UnaryPinStatement → LocalizedPinStatement → RankCoefficientExpansionV2Statement →
  SKPortable.RankFiberL2ContractionStatement.{0, 0} → SingleProjectionRanksStatement

end SKUpper
