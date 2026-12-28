module
public import SKUpper.Statements.II.RestartInnovationParts

@[expose] public section
namespace SKUpper

def RestartInnovationStatement : Prop :=
  RestartInnovationFiniteEventScoreStatement ∧
    RestartInnovationRestartLimitStatement ∧
    RestartInnovationPredictableInnovationStatement ∧
    RestartInnovationStrictFutureTailStatement

end SKUpper
