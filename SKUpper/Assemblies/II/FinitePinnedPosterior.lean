module
public import SKUpper.Statements.II.FinitePinnedPosterior

public section
namespace SKUpper

theorem finitePinnedPosterior_of_deps :
    FinitePinnedPosteriorLiftedFinitePosteriorStatement →
    FinitePinnedPosteriorBlockHessianCutoffStatement →
    FinitePinnedPosteriorStatement := fun posterior cutoff => ⟨posterior, cutoff⟩

end SKUpper
