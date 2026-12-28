module
public import SKUpper.Route.TaggedTiedFourRankedLaw
public import SKUpper.Route.TaggedTiedFourPairContinuation
import all SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

namespace SKUpper.Route

open Marked
open private scalarField scalarField_measurable scalarRootField_map
  scalarTransitionKernel_expectation scalarTerminal_sign_eq_gradient
  from SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

def tiedSixSpinSigns (σ : Fin 6 → Configuration 1) : ℝ :=
  (Paper.spinSign (σ 0 0) * Paper.spinSign (σ 1 0)) *
  (Paper.spinSign (σ 2 0) * Paper.spinSign (σ 3 0)) *
  (Paper.spinSign (σ 4 0) * Paper.spinSign (σ 5 0))

private theorem tiedFourPairContinuation_measurable (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (a b : Level) (hab : a ≤ b) :
    Measurable (tiedFourPairContinuation D a b) := by
  let K := nativeFuturePairKernelV4 (responseScalarRow D) a b
  let f : Configuration 1 × Configuration 1 → ℝ := fun s =>
    Paper.spinSign (s.1 0) * Paper.spinSign (s.2 0)
  have h : Measurable (fun x : RowEntrance 1 => ∫ s, f s ∂K x) :=
    ((measurable_of_finite f).stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hStart : Measurable (fun x : ℝ => ((0,fun _ => x) : RowEntrance 1)) :=
    measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id)
  convert h.comp hStart using 1
  funext x
  exact (tiedFourPairContinuation_eq_kernel D clock flow hN a b hab
    (0,fun _ => x)).symm

theorem tiedForkSix_rankedSignProduct_eq_transition {D : Trial} {s p q : Level}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (hs : s ≤ p) (hp : p ≤ q) {k : ℕ} (G : OriginalTree k) (pick : Fin 6 ↪ Fin k)
    (meets : ∀ i j, pairMeet G (pick i,pick j) = tiedFourRankMeet s p q i j) :
    let a := varianceMap D s
    let b := varianceMap D p
    let c := varianceMap D q
    (∫ σ, tiedSixSpinSigns σ ∂tiedForkSelectedSpinLaw D G pick) =
      scalarColumnTransition D 0 a (fun x =>
        tiedFourPairContinuation D a b x * tiedFourPairContinuation D a c x *
          scalarColumnGradient D a x ^ 2) 0 := by
  dsimp only
  let R := responseScalarRow D
  let a := varianceMap D s
  let b := varianceMap D p
  let c := varianceMap D q
  let T := rowTerminalFromV3 R a
  let P := nativeFuturePairKernelV4 R a b
  let Q := nativeFuturePairKernelV4 R a c
  let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
  let sign (σ : Configuration 1) := Paper.spinSign (σ 0)
  let f (y : Configuration 1 × Configuration 1) := sign y.1 * sign y.2
  let F := fun x => tiedFourPairContinuation D a b x * tiedFourPairContinuation D a c x *
    scalarColumnGradient D a x ^ 2
  have hab : a ≤ b := clock.1.2.2.2.2.1.monotone hs
  have hac : a ≤ c := clock.1.2.2.2.2.1.monotone (hs.trans hp)
  have he (x : RowEntrance 1) :
      (∫ σ : TiedForkSixSpins, tiedSixSpinSigns (tiedForkSixVector σ)
        ∂((P x).prod (Q x)).prod ((T x).prod (T x))) =
      F (scalarField x) := by
    change (∫ σ : TiedForkSixSpins, (fun y : (Configuration 1 × Configuration 1) ×
      (Configuration 1 × Configuration 1) => f y.1 * f y.2) σ.1 * f σ.2
        ∂((P x).prod (Q x)).prod ((T x).prod (T x))) = _
    rw [integral_prod_mul (fun y : (Configuration 1 × Configuration 1) ×
      (Configuration 1 × Configuration 1) => f y.1 * f y.2) f,
      integral_prod_mul f f]
    have hT : (∫ y, f y ∂(T x).prod (T x)) = scalarColumnGradient D a (scalarField x) ^ 2 := by
      change (∫ y : Configuration 1 × Configuration 1, sign y.1 * sign y.2 ∂(T x).prod (T x)) = _
      have hi : (∫ y, sign y ∂T x) = scalarColumnGradient D a (scalarField x) :=
        scalarTerminal_sign_eq_gradient flow D hN clock a x
      rw [integral_prod_mul sign sign, hi, pow_two]
    rw [hT]
    exact congrArg₂ (fun g h => g * h * scalarColumnGradient D a (scalarField x)^2)
      (tiedFourPairContinuation_eq_kernel D clock flow hN a b hab x)
      (tiedFourPairContinuation_eq_kernel D clock flow hN a c hac x)
  have hLaw := tiedForkSix_conditionalRankedLaw clock hs hp G pick meets tiedSixSpinSigns
  change (∫ σ, tiedSixSpinSigns σ ∂tiedForkSelectedSpinLaw D G pick) =
    scalarColumnTransition D 0 a F 0
  rw [hLaw]
  change (∫ x, (∫ σ : TiedForkSixSpins, tiedSixSpinSigns (tiedForkSixVector σ)
    ∂((P x).prod (Q x)).prod ((T x).prod (T x))) ∂μ) = _
  simp_rw [he]
  have hGrad : Measurable (scalarColumnGradient D a) :=
    (Paper.continuous_parisiGradient _ _).measurable.comp (measurable_const.prodMk measurable_id)
  have hF : Measurable F :=
    ((tiedFourPairContinuation_measurable D clock flow hN a b hab).mul
      (tiedFourPairContinuation_measurable D clock flow hN a c hac)).mul (hGrad.pow_const 2)
  rw [← integral_map scalarField_measurable.aemeasurable hF.aestronglyMeasurable,
    scalarRootField_map D clock a]
  exact scalarTransitionKernel_expectation D clock.1.2.2.1 0 a a.property.1 F hF 0

end SKUpper.Route
