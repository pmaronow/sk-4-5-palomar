module
public import SKUpper.Assemblies.II.RestartInnovationFiniteEventV2
public import SKUpper.Assemblies.II.RestartPredictableCompensatorV2
public import SKUpper.Assemblies.II.RestartStrictFuturePairingsV3

@[expose] public section
namespace SKUpper

theorem restartInnovationV4_of_deps :
    MarkedLimitStatement → RestartInnovationCompletedPastIndependenceV2Statement →
    (MarkedLimitShiftedStartingStateStatement → RestartInnovationConstantFiniteEventV2Statement) →
    (MarkedLimitStatement → RestartInnovationFiniteEventScoreStatement →
      RestartInnovationRestartLimitStatement) →
    (MarkedLimitStatement → RestartInnovationFiniteEventScoreStatement →
      RestartInnovationRestartLimitStatement → RestartPredictableCompensatorV2Statement) →
    (RestartInnovationFiniteEventScoreStatement → RestartInnovationRestartLimitStatement →
      RestartStrictFuturePhysicalPairingsV3Statement) → RestartInnovationStatement := by
  intro marked independent finiteCore restartCore compensateCore pair
  have brownian := restartInnovationBrownianDataV2_of_completedPastIndependence independent
  have finite := restartInnovationFiniteEventScoreV2_of_deps independent (finiteCore marked.2.1)
  have restart := restartCore marked finite
  have predict := restartInnovationPredictableV2_of_deps marked restart brownian
    (compensateCore marked finite restart)
  exact restartInnovationFromPhysicalPairingsV3_of_deps finite restart predict pair

end SKUpper
