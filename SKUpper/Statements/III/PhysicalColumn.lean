module
public import SKUpper.Statements.III.PhysicalColumnParts

@[expose] public section
namespace SKUpper

def PhysicalColumnStatement : Prop :=
  PhysicalColumnFullSiteHeatStatement ∧
  PhysicalColumnPrivateKernelFirstDerivativeStatement ∧
  PhysicalColumnPrivateKernelSecondDerivativeStatement ∧
  PhysicalColumnCommonDensityCancellationStatement ∧
  PhysicalColumnProtectedRowCovarianceStatement ∧
  PhysicalColumnFractionalColumnInterpolationStatement ∧
  PhysicalColumnPrivateDifferenceStatement ∧
  PhysicalColumnScalarFlowProductStatement ∧
  PhysicalColumnFirstRestSiteTransferStatement

end SKUpper
