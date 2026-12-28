module
public import SKUpper.Assemblies.Infrastructure.ConcreteClockAdmissibility
public import SKUpper.Marked.DyadicRowLimit
public import SKUpper.Proofs.RowPathComposition

public section

namespace SKUpper

theorem rowLimit_of_retainedPotentials_and_varianceMap
    (hpot : RetainedDyadicPotentialLocalUniformStatement)
    (hclock : VarianceMapTransportStatement) : RowLimitStatement :=
  Marked.rowLimit hpot (concreteClockAdmissibility_of_varianceMapTransport hclock)

theorem rowPathComposition_of_retainedPotentials_and_varianceMap
    (hpot : RetainedDyadicPotentialLocalUniformStatement)
    (hclock : VarianceMapTransportStatement) : RowPathCompositionStatement :=
  rowPathComposition_of_rowLimit (rowLimit_of_retainedPotentials_and_varianceMap hpot hclock)

end SKUpper
