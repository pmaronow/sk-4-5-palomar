module
public import QuantitativeFollowup.ScalarReferenceMultiplier
public import FRSB.ConstantMassParity
public import FRSB.UniformSpatialRegularity
public import FRSB.PotentialMeasureContinuity
public import Paper.ParisiSpatialSmooth
public import Paper.ParisiSolution
public import Paper.ParisiPDEWellPosed
public import FRSB.OptimalDiffusion
public import HexagonPaper.ScalarVarianceMartingaleDecay
public import FRSB.StoppedOptimalProcess
public import FRSB.MStochasticL2
public import QuantitativeFollowup.SupportingPrintedScalarStabilityChains
public import HexagonPaper.CurrentScalarBasics
public import FRSB.CurvatureIdentity
public import QuantitativeFollowup.ScalarMultiplierContinuity
public import QuantitativeFollowup.ScalarKernelBasics
public import HexagonPaper.ScalarChapterSix
public import QuantitativeFollowup.ScalarTransport
public import QuantitativeFollowup.ScalarResponseL2Operator
public import QuantitativeFollowup.ScalarMultiplierDomination

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

def RefMultNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.scalar_reference_multiplier)

def ScalarPDENativeStatement.{u, v} : Prop :=
  (type_of% @FRSB.parisiPotential_even) ∧
  (type_of% @FRSB.tendsto_spatialDerivativeBCF_of_weak.{u}) ∧
  (type_of% @FRSB.tendstoUniformlyOn_parisiPotential_of_weak.{v}) ∧
  (type_of% @Paper.parisiSpatialDerivatives_continuous_bounded) ∧
  (type_of% @Paper.parisiPotential_terminal) ∧
  (type_of% @Paper.parisiPDE_wellPosed) ∧
  (type_of% @FRSB.parisiSpatialJet_eq_iteratedDeriv) ∧
  (type_of% @FRSB.continuous_parisiSpatialJet_succ)

def ScalarStateNativeStatement : Prop :=
  (type_of% @FRSB.optimalState_integral_equation) ∧
  (type_of% @HexagonPaper.scalar_variance_magnetization_observed_condExp) ∧
  (type_of% @HexagonPaper.scalar_variance_magnetization_initial) ∧
  (type_of% @HexagonPaper.scalar_variance_brownian_coefficient) ∧
  (type_of% @HexagonPaper.scalar_variance_magnetization_stochastic_identity) ∧
  (type_of% @FRSB.stoppedCurvature_eq_physical) ∧
  (type_of% @FRSB.tendsto_optimalMLeftSum_L2)

def ScalarJetsNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.supporting_printed_scalar_spatial_bounds) ∧
  (type_of% @HexagonPaper.currentScalarPositiveSpatialJetBound)

def ScalarRightNativeStatement : Prop :=
  (type_of% @HexagonPaper.scalarVarianceK_eq_GammaPrime) ∧
  (type_of% @HexagonPaper.scalar_variance_Gamma_hasDerivWithinAt) ∧
  (type_of% @FRSB.GammaPrime_interval_integral)

def ScalarContNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.scalar_multiplier_continuity)

def ScalarKrootNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.scalarGamma_window_bound)

def ResponseNativeStatement : Prop :=
  (type_of% @HexagonPaper.scalar_response_identity) ∧
  (type_of% @QuantitativeFollowup.scalarLevelTransport_eq_affine) ∧
  (type_of% @QuantitativeFollowup.scalarResponseL2Operator_test_coeFn) ∧
  (type_of% @QuantitativeFollowup.strictMono_scalarLevelTransport)

def ResponseDomNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.scalar_multiplier_domination)

end SKUpper
