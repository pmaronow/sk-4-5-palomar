module
public import SKUpper.Marked.ContinuationDensityConvergence
public import SKUpper.Marked.Leaves

@[expose] public section

namespace SKUpper

theorem markedPositiveEdge_of_retainedPotentials :
    RetainedDyadicPotentialLocalUniformStatement → RowPotentialJointContinuityStatement →
      Marked.PositiveEdgeStatement :=
  freshEdgeNormalization_of_retainedPotentials

end SKUpper
