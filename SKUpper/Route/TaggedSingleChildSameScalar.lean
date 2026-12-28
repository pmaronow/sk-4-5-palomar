module
public import SKUpper.Route.TaggedSingleChildGradientCorrection
import all SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Route.TaggedMixedChildCenterNative
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKUpper.Route
open Marked
open private scalarResponseEndpoint_map scalarField scalarField_measurable scalarRootField_map
  scalarTransitionKernel_expectation from SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem taggedScalarPrefixIntegral_eq_transition (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (a : Level)
    (F : ℝ → ℝ) (hF : Measurable F) :
    let R := responseScalarRow D
    (∫ g, ∫ x, F (x 0) ∂edgeEndpoint R g 0 a 0 ∂rowRoot R) = scalarColumnTransition D 0 a F 0 := by
  dsimp only
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D clock
  let _ : IsProbabilityMeasure (rowRoot R) := (normalizedRowLawsV3.1 1 R hR).1
  have hTag (g : Couplings 1) : Measurable (fun y : Fin 1 → ℝ => (g,y)) := measurable_const.prodMk measurable_id
  have hEval : Measurable (fun y : Fin 1 → ℝ => y 0) := measurable_pi_apply 0
  have hp (g : Couplings 1) : (∫ x, F (x 0) ∂edgeEndpoint R g 0 a 0) = scalarColumnTransition D 0 a F 0 := by
    have h := scalarResponseEndpoint_map D clock 0 a a.property.1 (g,0)
    rw [rowFieldEndpointV3_apply R hR 0 a a.property.1 (g,0),Measure.map_map scalarField_measurable (hTag g)] at h
    change (edgeEndpoint R g 0 a 0).map (fun y => y 0) = _ at h
    rw [← integral_map hEval.aemeasurable hF.aestronglyMeasurable,h,
      scalarTransitionKernel_expectation D clock.1.2.2.1 0 a a.property.1 F hF]
    rfl
  calc
    _ = ∫ _g, scalarColumnTransition D 0 a F 0 ∂rowRoot R :=
      integral_congr_ae (.of_forall hp)
    _ = _ := by rw [integral_const,probReal_univ,one_smul]

theorem taggedScalarRootPrefixIntegral_eq_transition (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (a : Level)
    (F : ℝ → ℝ) (hF : Measurable F) :
    let R := responseScalarRow D
    (∫ x : RowEntrance 1, F (x.2 0) ∂(rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R)) =
      scalarColumnTransition D 0 a F 0 := by
  dsimp only
  change (∫ x, F (scalarField x) ∂_) = _
  rw [← integral_map scalarField_measurable.aemeasurable hF.aestronglyMeasurable,
    scalarRootField_map D clock a,
    scalarTransitionKernel_expectation D clock.1.2.2.1 0 a a.property.1 F hF]
  rfl

theorem taggedSourceFutureSquare_eq_columnTransition (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (a b : Level) (hab : a ≤ b) (x : RowEntrance 1) :
    sourceFutureSquare (responseScalarRow D) x.1 a b x.2 (fun σ => Paper.spinSign (σ 0)) =
      tiedFourPairContinuation D a b (x.2 0) := by
  rw [← nativeFuturePairKernelV4_integral _ (responseScalarRow_admissible D clock) _ _ _ hab]
  exact tiedFourPairContinuation_eq_kernel D clock flow hN a b hab x

theorem taggedStrictPairTail_eq (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (g : Couplings 1) (p : Level) (x : Fin 1 → ℝ) :
    let a := varianceMap D p
    (∫ r in Ioi p, taggedScalarPairFrom (responseScalarRow D) g a (varianceMap D r) x ∂freeMeasure D) =
      1 - (deriv (scalarColumnGradient D a) (x 0) + cdf D p * (scalarColumnGradient D a (x 0)) ^ 2) := by
  dsimp only
  have h := taggedNativeRetainedChildCorrection_eq_deriv D clock flow hN g p x
  unfold taggedNativeRetainedChildCorrection at h
  rw [taggedScalarTerminalMean_eq_gradient D clock flow hN] at h
  linarith only [h]

end SKUpper.Route
