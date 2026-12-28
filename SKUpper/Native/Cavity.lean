module
public import QuantitativeFollowup.FollowupCavityParameters
public import QuantitativeFollowup.AnisotropicMeasureState
public import HexagonPaper.TreeLikelihood
public import QuantitativeFollowup.AnisotropicRecordedObservationApproximation
public import QuantitativeFollowup.AnisotropicRecordedBinaryFreshLaw
public import QuantitativeFollowup.AnisotropicDyadicTail
public import HexagonPaper.CavityStreaming
public import QuantitativeFollowup.FollowupCavityNativeComparison
public import QuantitativeFollowup.FollowupCavityFullVarianceTraceActualSource
public import QuantitativeFollowup.FollowupCavityCppNativeTaylor
public import QuantitativeFollowup.FollowupCavityTraceCovarianceData
public import QuantitativeFollowup.FollowupCavityResidualPenalty
public import QuantitativeFollowup.FollowupCavityRestResponseTrace
public import QuantitativeFollowup.FollowupCavitySignedResponseLemma
public import QuantitativeFollowup.FollowupCavityTaylorRemainderLemma
public import QuantitativeFollowup.FollowupCavityThirdMoment
public import QuantitativeFollowup.FollowupCavityCubicSupremum
public import QuantitativeFollowup.FollowupCavityFourRestVarianceComparison
public import StochasticCalculus.MartingaleFourthMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

def CavityLawNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.followupCavityD_identity) ∧
  (type_of% @QuantitativeFollowup.followupCavityD_window) ∧
  (type_of% @QuantitativeFollowup.anisotropicMeasureState_equation) ∧
  (type_of% @QuantitativeFollowup.followupCavityRowCoupling_square)

def TreeNativeStatement : Prop :=
  (type_of% @HexagonPaper.tree_likelihood_arbitrary_profile) ∧
  (type_of% @QuantitativeFollowup.anisotropicRecordedEnergyProbability_measure) ∧
  (type_of% @QuantitativeFollowup.tendsto_anisotropicRecordedEnergyProbability_grid) ∧
  (type_of% @QuantitativeFollowup.anisotropicRecordedEnergyProbability_grid_finite_realization) ∧
  (type_of% @QuantitativeFollowup.anisotropicBinarySpinProbability_eq_fresh_pair) ∧
  (type_of% @QuantitativeFollowup.tendsto_anisotropicDyadicTailPotential)

def StreamNativeStatement : Prop :=
  (type_of% @HexagonPaper.cavity_streaming_arbitrary_profile)

def PositiveNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.cavityNative_positive_spin_comparison)

def StableTraceNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.followup_actual_full_variance_trace) ∧
  (type_of% @QuantitativeFollowup.followupCavityCppFunction_taylor)

def StableCovNativeStatement.{u, v} : Prop :=
  (type_of% @QuantitativeFollowup.followup_cavity_covariance_trace_data.{u}) ∧
  (type_of% @QuantitativeFollowup.cavityResidualPenaltyAt_eq_square) ∧
  (type_of% @QuantitativeFollowup.cavityRestResponseTrace_hasSum.{v})

def StableSignNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.followup_signed_response_estimate)

def StableTaylorNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.followup_cavity_taylor_remainder) ∧
  (type_of% @QuantitativeFollowup.cavityCubicPairMoment_eq_fresh) ∧
  (type_of% @QuantitativeFollowup.cavityPhysicalCubicSupremum_bounds)

def StableRestNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.followup_cavity_four_rest_variance_comparison)

def QuarticNativeStatement.{u} : Prop :=
  ∀ {W : Type u} [𝓜 : MeasurableSpace W]
    {P : Measure[𝓜] W} {V : Filtration ℕ 𝓜} [SigmaFiniteFiltration P V]
    {M : ℕ → W → ℝ},
    Martingale M V P → (∀ i, MemLp (M i) 4 P) → ∀ n : ℕ,
    (∑ i ∈ Finset.range n, ∫ ω, (M (i + 1) ω - M i ω) ^ 4 ∂P) ≤
      3 * ∫ ω, M n ω ^ 4 ∂P
end SKUpper
