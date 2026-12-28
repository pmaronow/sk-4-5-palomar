module
public import Solution
public import Paper.ParisiPDEFormula
public import QuantitativePaper.VectorMeasureFunctional
public import QuantitativePaper.ScalarVariational
public import QuantitativePaper.Completion
public import QuantitativePaper.VectorInterpolationDerivative
public import QuantitativePaper.InterpolationEnvelope
public import QuantitativePaper.VectorInterpolationLipschitz
public import QuantitativePaper.VectorInterpolationDefectBounds
public import QuantitativePaper.VectorMeasureMinimizer
public import QuantitativeFollowup.FoundationScalarTrialConstants
public import QuantitativeFollowup.ScalarTrialMeasure
public import QuantitativeFollowup.ChenSK
public import QuantitativePaper.NormalizedMoments
public import QuantitativePaper.UniformEnergyVarianceLower
public import QuantitativeFollowup.FoundationMeanBias
public import QuantitativePaper.GroundQuantitativePassage
public import QuantitativePaper.EnergyMomentIdentity
public import QuantitativePaper.VectorDyadicLimit
public import QuantitativePaper.VectorTailDyadicLimit
public import QuantitativePaper.VectorDyadicGradient
public import Paper.ParisiGridScheme
public import Paper.ParisiCDFGrid
public import QuantitativePaper.VectorMeasureState
public import QuantitativePaper.VectorMeasureDisorderTilt
public import QuantitativePaper.VectorMeasureSpinLaw
public import QuantitativePaper.VectorConditionalReplicaLaw
public import QuantitativePaper.VectorConditionalReplicaMoments
public import QuantitativeFollowup.FoundationMartingaleContact
public import QuantitativePaper.VectorMeasureSpatialContinuity
public import QuantitativePaper.VectorMeasureKernelMean
public import QuantitativeFollowup.SupportingPrintedFreeQuantile
public import QuantitativeFollowup.ParisiFreeMeasure

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

def PressureNativeStatement : Prop :=
  (type_of% @SKMeanBias.pressure_eq_original) ∧
  (type_of% @SKMeanBias.parisiLimit_eq_variational) ∧
  (type_of% @SKMeanBias.finiteBias_eq_original) ∧
  (type_of% @SKMeanBias.thermodynamic_limit) ∧
  (type_of% @Paper.physicalParisiFormula)

def EndOldNativeStatement : Prop :=
  (type_of% @QuantitativePaper.vectorMeasureFunctional_one) ∧
  (type_of% @QuantitativePaper.vectorMeasureFunctional_of_ne)

def EndScalarNativeStatement : Prop :=
  (type_of% @QuantitativePaper.vectorMeasureFunctional_zero) ∧
  (type_of% @QuantitativePaper.mem_scalarFloor_iff)

def CompleteNativeStatement : Prop :=
  (type_of% @QuantitativePaper.completedFractionalPressure_eq)

def DerivativeNativeStatement : Prop :=
  (type_of% @QuantitativePaper.hasDerivAt_vectorMeasureFunctional_interpolation)

def EnvelopeNativeStatement : Prop :=
  (type_of% @QuantitativePaper.interpolation_envelope) ∧
  (type_of% @QuantitativePaper.vectorMeasureFunctional_interpolation_lipschitz) ∧
  (type_of% @QuantitativePaper.vectorInterpolationDefect_bounds)

def MinNativeStatement : Prop :=
  (type_of% @QuantitativePaper.exists_vectorMeasure_minimizer) ∧
  (type_of% @QuantitativePaper.continuous_vectorMeasureFunctional)

def FloorNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.foundation_scalar_trial_constants) ∧
  (type_of% @QuantitativeFollowup.scalarClippedTrialMeasure_cdf)

def MidpointNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.convexOn_normalizedEnergyMoment) ∧
  (type_of% @QuantitativePaper.normalizedEnergyMoment_zero) ∧
  (type_of% @QuantitativePaper.normalizedEnergyMoment_of_ne)

def SignNativeStatement : Prop :=
  (type_of% @QuantitativePaper.energyMeanDeficit_nonneg) ∧
  (type_of% @QuantitativeFollowup.foundation_mean_bias)

def UnitsNativeStatement : Prop :=
  (type_of% @QuantitativePaper.energyMeanDeficit_eq_pressure_gap) ∧
  (type_of% @QuantitativePaper.energyComparisonError_eq_fractional_gap) ∧
  (type_of% @QuantitativePaper.completedEnergyLaplace_eq_original)

def VectorPotentialNativeStatement : Prop :=
  (type_of% @QuantitativePaper.tendsto_vectorDyadicPotential) ∧
  (type_of% @QuantitativePaper.tendsto_vectorDyadicTailPotential) ∧
  (type_of% @QuantitativePaper.tendsto_vectorDyadicTailGradient) ∧
  (type_of% @QuantitativePaper.vectorDyadicTailGradient_eq_gradient) ∧
  (type_of% @QuantitativePaper.vectorMeasureFunctional_CDFDistance_abs_sub_le) ∧
  (type_of% @Paper.parisiGridSchemeOverlap_one) ∧
  (type_of% @Paper.tendsto_parisiCDFDistance_grid)

def VectorLawNativeStatement : Prop :=
  (type_of% @QuantitativePaper.vectorMeasureState_equation) ∧
  (type_of% @QuantitativePaper.vectorMeasureDisorderTilt_probability) ∧
  (type_of% @QuantitativePaper.vectorMeasureSpinPathLaw_probability)

def VectorKernelNativeStatement : Prop :=
  (type_of% @QuantitativePaper.vectorConditionalTerminalSpinKernel_condExp) ∧
  (type_of% @QuantitativePaper.vectorConditionalTerminalSpinKernel_first_moment) ∧
  (type_of% @QuantitativePaper.vectorConditionalTerminalSpinKernel_second_moment)

def ContactNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.foundation_martingale_contact)

def HessianContNativeStatement : Prop :=
  (type_of% @QuantitativePaper.continuous_vectorMeasureHessian) ∧
  (type_of% @QuantitativePaper.continuous_vectorMeasureSpinMean_path)

def FreeRankNativeStatement : Prop :=
  (type_of% @QuantitativeFollowup.parisiFreeQuantile_printed_inf) ∧
  (type_of% @QuantitativeFollowup.parisiFreeQuantile_printed_open_map) ∧
  (type_of% @QuantitativeFollowup.parisiFreeQuantile_printed_cumulative) ∧
  (type_of% @QuantitativeFollowup.root_add_parisiFreeMeasure) ∧
  (type_of% @QuantitativeFollowup.parisiFreeMeasure_eq_sub) ∧
  (type_of% @QuantitativeFollowup.parisiFreeMeasure_cdf) ∧
  (type_of% @QuantitativeFollowup.parisiFreeMeasure_univ)

end SKUpper
