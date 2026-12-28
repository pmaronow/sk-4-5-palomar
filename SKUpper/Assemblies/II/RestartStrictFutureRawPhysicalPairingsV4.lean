module
public import SKUpper.Statements.II.RestartStrictFutureRawPhysicalPairingsV4
public import SKUpper.Statements.II.RestartStrictFuturePairingsV3
public import SKUpper.Assemblies.II.RestartStrictFuturePredictableRepresentative
public import SKUpper.Assemblies.II.RestartInnovationV4

@[expose] public section
noncomputable section

open MeasureTheory Set QuantitativePaper

namespace SKUpper

theorem restartStrictFuturePhysicalPairingsV3_of_rawPhysicalPairingsV4
    (hMarked : MarkedLimitShiftedStartingStateStatement)
    (hRaw : RestartStrictFutureRawPhysicalPairingsV4Statement) :
    RestartInnovationFiniteEventScoreStatement → RestartInnovationRestartLimitStatement →
      RestartStrictFuturePhysicalPairingsV3Statement := by
  intro _ hRestart D hN hρ Ω _ X a b hab hX E hE p ζ hζ C J hCm hJm hCb hJb hC hJ F hF P T i
  obtain ⟨g, hg, hEq⟩ :=
    strictFutureScore_predictable_representative X a b E C J hCm hJm hCb hJb hC hJ F hF i
  refine ⟨g, hg, hEq, fun s A has hsb hA => ?_⟩
  have hFs : (F s : MeasurableSpace Ω) = X.past a s :=
    (hF s).trans (congrArg (X.past a) (max_eq_right has))
  have hAp : MeasurableSet[X.past a s] A := hFs ▸
    (show MeasurableSet[(F s : MeasurableSpace Ω)] A from hA)
  refine (hRaw hMarked hRestart D hN hρ Ω X a b hab hX E hE p ζ hζ C J hCm hJm hCb hJb hC hJ
    i s A has hsb hAp).trans (integral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [hEq] with u hu using hu.symm

theorem restartInnovationV5_of_deps :
    MarkedLimitStatement → RestartInnovationCompletedPastIndependenceV2Statement →
    (MarkedLimitShiftedStartingStateStatement → RestartInnovationConstantFiniteEventV2Statement) →
    (MarkedLimitStatement → RestartInnovationFiniteEventScoreStatement →
      RestartInnovationRestartLimitStatement) →
    (MarkedLimitStatement → RestartInnovationFiniteEventScoreStatement →
      RestartInnovationRestartLimitStatement → RestartPredictableCompensatorV2Statement) →
    RestartStrictFutureRawPhysicalPairingsV4Statement → RestartInnovationStatement := by
  intro marked independent finite commonRestart compensate pair
  exact restartInnovationV4_of_deps marked independent finite commonRestart compensate
    (restartStrictFuturePhysicalPairingsV3_of_rawPhysicalPairingsV4 marked.2.1 pair)

end SKUpper
