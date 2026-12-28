module
public import SKUpper.Statements.II.FinitePinnedPosteriorParts

@[expose] public section
namespace SKUpper

def FinitePinnedPosteriorStatement : Prop :=
  FinitePinnedPosteriorLiftedFinitePosteriorStatement ∧
    FinitePinnedPosteriorBlockHessianCutoffStatement

end SKUpper
