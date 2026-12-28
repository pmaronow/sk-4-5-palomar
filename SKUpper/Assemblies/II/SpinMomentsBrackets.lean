module
public import SKUpper.Statements.II.SpinMomentsBrackets

@[expose] public section
namespace SKUpper

theorem spinMomentsBrackets_of_deps :
    SpinMomentsBracketsConditionalMomentsStatement →
    SpinMomentsBracketsMatrixOrderStatement →
    SpinMomentsBracketsMeanEvolutionStatement →
    SpinMomentsBracketsStochasticStatement →
    SpinMomentsBracketsStatement :=
  fun moments order evolution stochastic => ⟨moments, order, evolution, stochastic⟩

end SKUpper
