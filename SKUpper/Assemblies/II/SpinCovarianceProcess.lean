module
public import SKUpper.Statements.II.SpinCovarianceProcessParts
public import QuantitativePaper.VectorCovarianceTraceMeasurability
public import QuantitativeFollowup.FollowupCavityThreeEndpointKernel
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open scoped BigOperators
namespace SKUpper

private theorem measurable_restartSpinWeight (D : Trial) (q : Level) (σ : Configuration D.N) :
    Measurable (fun z : Sample D => jointSpinWeight D q z σ) := by
  let K := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have state := (measurable_uncurry_vectorMeasureState (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D)).comp
      ((measurable_const (a := (q : ℝ).toNNReal)).prodMk
        (measurable_fst : Measurable (fun z : Sample D => z.1)))
  exact ((K.measurable_coe (measurableSet_singleton σ)).comp
    ((measurable_fst.fst : Measurable (fun z : Sample D => z.1.1)).prodMk state)).ennreal_toReal

theorem jointSpinVersion_of_shiftedRestart :
    ShiftedRestartSpinContinuityStatement → JointSpinVersionStatement := by
  intro h D hρ
  constructor
  · intro σ
    change Measurable (Function.uncurry (fun (q : Level) (z : Sample D) => jointSpinWeight D q z σ))
    exact measurable_uncurry_of_continuous_of_measurable
      (fun z => h D hρ z.1 σ) (fun q => measurable_restartSpinWeight D q σ)
  · intro q σ
    filter_upwards [vectorConditionalTerminalSpinKernel_eq_endpoint
      (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q] with z hz
    change (cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
      (z.1.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (q : ℝ).toNNReal z.1)).real {σ} = (terminalKernel D q z).real {σ}
    exact congrArg (fun μ : Measure (Configuration D.N) => μ.real {σ}) hz.symm

theorem jointRestartCovariance_of_jointSpinVersion :
    JointSpinVersionStatement → JointRestartCovarianceStatement := by
  intro h D hρ i j
  have hmean := measurable_vectorMeasureSpinMean_joint (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D)
  have hi := ((EuclideanSpace.proj i).continuous.measurable).comp hmean
  have hj := ((EuclideanSpace.proj j).continuous.measurable).comp hmean
  exact (Finset.measurable_sum _ (fun σ _ =>
    ((h D hρ).1 σ).const_mul (Paper.spinSign (σ i) * Paper.spinSign (σ j)))).sub (hi.mul hj)

theorem jointRestartCovariance_of_deps :
    ShiftedRestartSpinContinuityStatement → JointRestartCovarianceStatement :=
  fun h => jointRestartCovariance_of_jointSpinVersion (jointSpinVersion_of_shiftedRestart h)

theorem spinCovarianceProcess_of_deps :
    ShiftedRestartSpinContinuityStatement →
    JointRestartCovarianceStatement → SpinCovarianceProcessStatement := by
  intro continuousWeights joint D hρ i j
  refine ⟨joint D hρ i j, ?_⟩
  intro z
  have hmean := continuous_vectorMeasureSpinMean_path D.profile.val D.β
    (oldTime D) (oldTimeBound D) z.1
  have hi := (EuclideanSpace.proj i).continuous.comp hmean
  have hj := (EuclideanSpace.proj j).continuous.comp hmean
  exact (continuous_finsetSum _ (fun σ _ =>
    (continuous_const (y := Paper.spinSign (σ i) * Paper.spinSign (σ j))).mul
      (continuousWeights D hρ z.1 σ))).sub (hi.mul hj)

end SKUpper
