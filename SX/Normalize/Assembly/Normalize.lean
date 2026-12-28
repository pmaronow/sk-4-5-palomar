module
public import SX.Normalize.Assembly.Physical
public import SX.Normalize.Assembly.Correction

@[expose] public section
namespace SKSharp

theorem normalize_of_leaves (rank : NormRankTransportStatement)
    (mean : NormPhysicalMeanStatement) (alg : NormClockAlgebraStatement)
    (factor : NormFactorStatement) (transfer : NormScaleTransferStatement) :
    NormalizeStatement :=
  normalize_of_parts (normPhysical_of_leaves rank mean alg)
    (normResponse_of_leaves factor transfer)

end SKSharp
