module
public import SKUpper.Statements.II.SupportTraceParts

@[expose] public section
namespace SKUpper

theorem supportTrace_of_deps :
    SpinMomentsBracketsStatement → SupportTraceSlopeStatement →
    SupportTraceMatrixStatement → SupportTraceStatement := by
  intro spin slope matrix D trial q support
  obtain ⟨nonneg, mean, hessian⟩ := slope spin.2.2.1 D trial q support
  obtain ⟨mixed, covariance⟩ := matrix spin.2.1 D trial q support hessian
  exact ⟨trial.2.2.2 q support, nonneg, mean, hessian, mixed, covariance⟩

end SKUpper
