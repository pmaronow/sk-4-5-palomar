module
public import QuantitativeFollowup.FoundationDecomposition
public import QuantitativePaper.VectorReplicaDefectDecomposition
public import HexagonPaper.MomentsVariance
public import QuantitativePaper.FreeTraceCutoff
public import HexagonPaper.MeanCovariance
public import QuantitativeFollowup.DirectionalCovarianceDecay
public import QuantitativeFollowup.VectorMeanIncrementEndpoints
public import QuantitativePaper.VectorMeasureOverlapScore
public import QuantitativeFollowup.FinitePosteriorBL
public import QuantitativePaper.VectorIntegratedCovariance
public import QuantitativePaper.VectorScoreEnergyLimit
public import QuantitativePaper.VectorMeasureCovarianceTrace
public import HexagonPaper.Posterior
public import QuantitativeFollowup.VectorCenteredKernelComparison
public import FRSB.ParisiMinimizerGeometry
public import FRSB.SupportQuotient
public import FRSB.FullSupport
public import FRSB.ParisiStrictConvexity
public import QuantitativeFollowup.ScalarDensity
public import QuantitativeFollowup.ScalarRootDensityMeasure

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

def DecompNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.foundation_overlap_decomposition) ∧
  (type_of% @QuantitativePaper.vectorConditionalReplicaDefect_decomposition)

def WindowVarNativeStatement : Prop :=
  (type_of% @HexagonPaper.vector_quantile_interval_variance_128)

def TraceFloorNativeStatement : Prop :=
  (type_of% @QuantitativePaper.vector_free_trace_floor_bound)

def LongitudinalNativeStatement : Prop :=
  (type_of% @HexagonPaper.mean_direction_covariance_341)

def DirectionNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.directional_covariance_decay)

def IncrementNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.vector_mean_increment_towards_support_full)

def ScoreNativeStatement : Prop :=
  (type_of% @QuantitativePaper.vectorMeasureOverlapScore_bound)

def PinBLNativeStatement.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [Nonempty ι]
    (V f : EuclideanSpace ℝ ι → ℝ)
    [IsProbabilityMeasure (QuantitativeFollowup.posteriorDensityMeasure V)],
    ContDiff ℝ 4 V → ContDiff ℝ 3 f →
    ∀ (r A₁ A₂ B₀ B₁ B₂ Kf : ℝ), 0 < r →
    (∀ x z, r * ‖z‖ ^ 2 ≤ QuantitativeFollowup.directionalHessian V x z) →
    (∀ x, |f x| ≤ Kf) →
    (∀ x, ‖iteratedFDeriv ℝ 3 V x‖ ≤ A₁) →
    (∀ x, ‖iteratedFDeriv ℝ 4 V x‖ ≤ A₂) →
    (∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ B₀) →
    (∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B₁) →
    (∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ B₂) →
    variance f (QuantitativeFollowup.posteriorDensityMeasure V) ≤
      ∫ x, inner ℝ (gradient f x)
        ((Ring.inverse (QuantitativeFollowup.hessianOperator V x)) (gradient f x))
        ∂QuantitativeFollowup.posteriorDensityMeasure V

def PlantedFiniteNativeStatement : Prop :=
  (type_of% @QuantitativePaper.vectorJoint_weightedOverlap_variance_le_integrated_covariance)

def PlantedLimitNativeStatement : Prop :=
  (type_of% @QuantitativePaper.vectorMeasureWeightedOverlapScore_variance_le_energy) ∧
  (type_of% @QuantitativePaper.vectorMeasureHessianMatrix_trace_square)

def PosteriorNativeStatement : Prop :=
  (type_of% @HexagonPaper.posterior_self_overlap_both_models) ∧
  (type_of% @HexagonPaper.posterior_self_overlap_zero)

def WindowDensityNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.vectorCenteredKernelScore_future_comparison) ∧
  (type_of% @QuantitativeFollowup.vectorCenteredKernelScore_past_comparison)

def SelectedNativeStatement : Prop :=
  (type_of% @FRSB.isParisiMinimizer_selected) ∧
  (type_of% @FRSB.parisiMeasure_no_atom_zero_of_support_interval) ∧
  (type_of% @FRSB.selected_minimizer_full_support) ∧
  (type_of% @FRSB.parisiMinimizer_unique)

def RefUpperNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.scalar_density_bound_uniform_minimizers)

def RefLowerNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.scalar_root_density_measure_lower)

end SKUpper
