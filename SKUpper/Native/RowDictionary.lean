module
public import SKUpper.Native.PhysicalDictionary

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

def physicalRow (D : Trial) : CascadeRow D.N :=
  { μ := D.profile.val, s := D.s, bondVar := fun _ => D.β^2*oldTime D/(D.N:ℝ),
    bondShift := fun _ => 0, clock := fun _ q => fieldSpeed D.β D.ρ*(q:ℝ) }

def uncompletedFunctional (D : Trial) :=
  Real.log (rootNormalizer (physicalRow D))/((D.N:ℝ)*D.s) -
    fieldSpeed D.β D.ρ/2 * ∫ q in (0:ℝ)..1, q*cdf D q

def InteriorCompletionStatement : Prop := ∀ D : Trial,
  fieldFunctional D.N D.β D.ρ D.s D.profile.val =
    uncompletedFunctional D + completionShift D.N D.β D.ρ D.s

def nativeFloorRange (D : Trial) : D.s ∈ Icc (0:ℝ) 1 := by
  constructor <;> linarith [D.floorRange.1,D.floorRange.2]

def HessianFieldTimeStatement : Prop := ∀ D : Trial,
  type_of% (QuantitativePaper.continuous_vectorMeasureHessian (n := D.N) D.profile.val
    D.β (oldTime D) (oldTimeBound D))

def DyadicFieldTimeStatement : Prop := ∀ (D : Trial) (q : Level),
  type_of% (QuantitativePaper.tendsto_vectorDyadicTailPotential (n := D.N) D.profile.val
    D.β (oldTime D) q (oldTimeBound D) q.property)

def EarlierDirectionStatement : Prop := ∀ (D : Trial) (ht : oldTime D < 1),
  type_of% (QuantitativeFollowup.directional_covariance_decay D.positiveSize D.profile.val D.β
    (oldTime D) D.s D.positiveBeta.ne' ht D.floorRange.1 D.profile.property)

def RawDensityFlankStatement : Prop := ∀ (D : Trial) (ht : oldTime D < 1),
  (type_of% (QuantitativeFollowup.vectorCenteredKernelScore_future_comparison D.positiveSize
    D.profile.val D.s D.β (oldTime D) D.s D.positiveBeta.ne' ht)) ∧
  (type_of% (QuantitativeFollowup.vectorCenteredKernelScore_past_comparison (n := D.N)
    D.profile.val D.s D.β (oldTime D) D.s D.positiveBeta.ne' ht))

def TransportResponseStatement : Prop := ∀ (D : Trial) (hd : 0 < scalarSpeed D),
  type_of% (HexagonPaper.scalar_response_identity (scalarSpeed D) hd D.profile.val D.s
    (nativeFloorRange D) D.profile.property)

def ResponseFormStatement : Prop := ∀ (D : Trial) (hd : scalarSpeed D ∈ Icc (D.β^2/2) (D.β^2)),
  type_of% (QuantitativeFollowup.scalar_multiplier_domination D.β D.positiveBeta (scalarSpeed D) hd
    D.profile.val D.s (nativeFloorRange D) D.profile.property)

def IdentityRowComparisonStatement : Prop := ∀ (D : Trial) (hn : 0 < D.N-1) (ht : D.ρ ∈ Ioc (0:ℝ) 1) (hf : D.s ≤ cdf D 0),
  type_of% (QuantitativeFollowup.cavityNative_positive_spin_comparison (n := D.N-1) hn D.β D.ρ D.positiveBeta ht D.profile.val D.s (nativeFloorRange D) hf)

def IdentityRowTraceStatement : Prop := ∀ (D : Trial) (hn : 0 < D.N-1) (ht : D.ρ ∈ Ioc (0:ℝ) 1) (he : freeMeasure D {(1:Level)} = 0),
  type_of% (QuantitativeFollowup.followup_actual_full_variance_trace (D.N-1) hn D.β D.ρ D.positiveBeta ht D.profile.val D.s (nativeFloorRange D) D.profile.property he)

def IdentityRowCovarianceStatement.{u} : Prop := ∀ (D : Trial) (hn : 0 < D.N-1) (ht : D.ρ ∈ Ioc (0:ℝ) 1) (he : freeMeasure D {(1:Level)} = 0),
  type_of% (QuantitativeFollowup.followup_cavity_covariance_trace_data.{u} (D.N-1) D.β D.ρ D.positiveBeta ht D.profile.val D.s (nativeFloorRange D) D.profile.property he)

def IdentityRowSignedStatement : Prop := ∀ (D : Trial) (hn : 0 < D.N-1) (ht : D.ρ ∈ Ioc (0:ℝ) 1),
  type_of% (QuantitativeFollowup.followup_signed_response_estimate (n := D.N-1) hn D.profile.val D.β D.ρ D.s D.positiveBeta ht (nativeFloorRange D) D.profile.property)

def IdentityRowTaylorStatement : Prop := ∀ (D : Trial) (hn : 0 < D.N-1) (ht : D.ρ ∈ Ioc (0:ℝ) 1) (hf : D.s ≤ cdf D 0),
  type_of% (QuantitativeFollowup.followup_cavity_taylor_remainder (n := D.N-1) hn D.β D.ρ D.positiveBeta ht D.profile.val D.s (nativeFloorRange D) hf)

def IdentityRowRestStatement : Prop := ∀ (D : Trial) (hn : 0 < D.N-1) (ht : D.ρ ∈ Ioc (0:ℝ) 1) (hs : D.s ∈ Ioo (0:ℝ) 1),
  type_of% (QuantitativeFollowup.followup_cavity_four_rest_variance_comparison (n := D.N-1) hn D.profile.val D.β D.ρ D.s D.positiveBeta ht hs D.profile.property)

end SKUpper
