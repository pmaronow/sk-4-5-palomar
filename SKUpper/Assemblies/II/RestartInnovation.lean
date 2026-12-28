module
public import SKUpper.Statements.II.RestartInnovation

public section
namespace SKUpper

theorem restartInnovation_of_deps :
    RestartInnovationFiniteEventScoreStatement →
    RestartInnovationRestartLimitStatement →
    RestartInnovationPredictableInnovationStatement →
    RestartInnovationStrictFutureTailStatement →
    RestartInnovationStatement := fun finite restart innovation strict =>
      ⟨finite, restart, innovation, strict⟩

end SKUpper
