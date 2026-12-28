module
public import SKUpper.Statements.III.SingleForkStationarityParts

@[expose] public section
namespace SKUpper

def SingleForkStationarityStatement : Prop :=
  SingleForkStationaritySingleSourcePrimitiveStatement ∧
  SingleForkStationarityNearCurvaturePriceStatement ∧
  SingleForkStationarityFarShellParityStatement

end SKUpper
