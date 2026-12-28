module
public import SKUpper.Statements.IV.ActualCurvatureParts

@[expose] public section
namespace SKUpper

def ActualCurvatureStatement : Prop :=
  ActualCurvatureActualSpeedJetsStatement ∧
  ActualCurvatureCurvatureIntervalStatement ∧
  ActualCurvatureRightCurvatureTraceStatement ∧
  ActualCurvatureLowerRootCurvatureStatement ∧
  ActualCurvatureNearCurvatureVariationStatement

end SKUpper
