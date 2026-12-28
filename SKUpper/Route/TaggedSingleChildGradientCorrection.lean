module
public import SKUpper.Route.TaggedSingleChildPairValue
public import SKUpper.Route.TaggedMixedChildCenterNative
public import SKUpper.Route.TaggedTiedFourPairContinuation
import all SKUpper.Route.TaggedSingleChildPairValue
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.Route.TaggedMixedChildCenterNative
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKUpper.Route
open Marked
open private responseScalarRow_admissible testedChildContribution from SKUpper.Assemblies.III.TaggedLaterV3
open private scalarField scalarField_measurable scalarTerminal_sign_eq_gradient scalarResponseEndpoint_map
  scalarTransitionKernel_expectation from SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

theorem taggedScalarTerminalMean_eq_gradient (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (g : Couplings 1) (a : Level) (x : Fin 1 → ℝ) :
    taggedScalarTerminalMean (responseScalarRow D) g a x = scalarColumnGradient D a (x 0) := by
  unfold taggedScalarTerminalMean
  rw [scalarTailLaw_eq (D := D) clock a (g,x)]
  exact scalarTerminal_sign_eq_gradient flow D hN clock a (g,x)

theorem taggedScalarPairFrom_eq_columnTransition (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (g : Couplings 1) (a b : Level) (hab : a ≤ b) (x : Fin 1 → ℝ) :
    taggedScalarPairFrom (responseScalarRow D) g a b x = tiedFourPairContinuation D a b (x 0) := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D clock
  let F := fun y : ℝ => scalarColumnGradient D b y ^ 2
  have hf : Measurable F :=
    ((Paper.continuous_parisiGradient _ _).comp (continuous_const.prodMk continuous_id)).measurable.pow_const 2
  have htag : Measurable (fun y : Fin 1 → ℝ => (g,y)) := measurable_const.prodMk measurable_id
  have hMap := scalarResponseEndpoint_map D clock a b hab (g,x)
  rw [rowFieldEndpointV3_apply R hR a b hab (g,x),Measure.map_map scalarField_measurable htag] at hMap
  change (edgeEndpoint R g a b x).map (fun y => y 0) = _ at hMap
  unfold taggedScalarPairFrom
  simp_rw [taggedScalarTerminalMean_eq_gradient D clock flow hN]
  change (∫ y, F (y 0) ∂edgeEndpoint R g a b x) = _
  have hu : Measurable (fun y : Fin 1 → ℝ => y 0) := measurable_pi_apply 0
  rw [← integral_map hu.aemeasurable hf.aestronglyMeasurable,hMap,
    scalarTransitionKernel_expectation D clock.1.2.2.1 a b hab F hf]
  rfl

theorem taggedNativeRetainedChildCorrection_eq_deriv (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (g : Couplings 1) (p : Level) (x : Fin 1 → ℝ) :
    taggedNativeRetainedChildCorrection D g p x =
      deriv (scalarColumnGradient D (varianceMap D p)) (x 0) := by
  let a := varianceMap D p
  let ν := parisiFreeMeasure (imageProfile D) D.s
  let F := fun t : Level => tiedFourPairContinuation D a t (x 0)
  let M := StrictMono.monotone clock.1.2.2.2.2.1
  obtain ⟨hi,he⟩ := testedChildContribution flow D hN clock.1.2.2.1 clock.2.2.1 a (x 0)
  have hpre : varianceMap D ⁻¹' Ioi a = Ioi p := by
    ext t
    exact clock.1.2.2.2.2.1.lt_iff_lt
  have hmap : ((freeMeasure D).restrict (Ioi p)).map (varianceMap D) = ν.restrict (Ioi a) := by
    rw [← hpre,← Measure.restrict_map M.measurable measurableSet_Ioi]
    exact congrArg (fun μ : Measure Level => μ.restrict (Ioi a)) clock.2.2.2.1
  have hTail : (∫ t in Ioi p, taggedScalarPairFrom (responseScalarRow D) g a (varianceMap D t) x
      ∂freeMeasure D) = ∫ t in Ioi a, F t ∂ν := by
    calc
      _ = ∫ t in Ioi p, F (varianceMap D t) ∂freeMeasure D := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact taggedScalarPairFrom_eq_columnTransition D clock flow hN g a (varianceMap D t) (M ht.le) x
      _ = _ := by
        rw [← hmap]
        refine (integral_map M.measurable.aemeasurable ?_).symm
        rw [hmap]
        exact hi.aestronglyMeasurable
  unfold taggedNativeRetainedChildCorrection
  rw [hTail,taggedScalarTerminalMean_eq_gradient D clock flow hN]
  have hh := (clock.2.1 p).1
  dsimp only [F,tiedFourPairContinuation,ν]
  rw [← hh]
  linarith only [he]

end SKUpper.Route
