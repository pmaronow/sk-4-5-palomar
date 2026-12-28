module
public import SKUpper.Route.TaggedTiedFourRankedLaw
public import SKUpper.Route.TaggedFourSpin
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.Route.TaggedTiedFourConditional
import all SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
import all SKUpper.Assemblies.III.TaggedLaterV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical

namespace SKUpper.Route

open Marked
open private scalarTerminal_sign_eq_gradient scalarField from SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def taggedSixSignRead (σ : Fin 6 → Configuration 1) : ℝ :=
  ((Paper.spinSign (σ 0 0) * Paper.spinSign (σ 1 0)) *
    (Paper.spinSign (σ 2 0) * Paper.spinSign (σ 3 0))) *
    (Paper.spinSign (σ 4 0) * Paper.spinSign (σ 5 0))

theorem taggedSixSign_trueMeets {D : Trial} {s p q : Level}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (hs : s ≤ p) (hp : p ≤ q) {k : ℕ} (G : OriginalTree k)
    (pick : Fin 6 ↪ Fin k) (meets : ∀ i j, pairMeet G (pick i,pick j) = tiedFourRankMeet s p q i j) :
    let R := responseScalarRow D
    let a := varianceMap D s
    let b := varianceMap D p
    let c := varianceMap D q
    let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
    let sign := fun σ : Configuration 1 => Paper.spinSign (σ 0)
    taggedScalarSpinMoment D G (fun σ => taggedSixSignRead (σ ∘ pick)) =
      ∫ x : RowEntrance 1, (sourceFutureSquare R x.1 a b x.2 sign *
        sourceFutureSquare R x.1 a c x.2 sign) * (scalarColumnGradient D a (x.2 0)) ^ 2 ∂μ := by
  dsimp only
  have hRead : taggedScalarSpinMoment D G (fun σ => taggedSixSignRead (σ ∘ pick)) =
      ∫ z, taggedSixSignRead z ∂tiedForkSelectedSpinLaw D G pick := by
    unfold tiedForkSelectedSpinLaw taggedScalarSpinMoment
    have hm : Measurable (fun (z : RawSample 1 G.tree) (i : Fin 6) => spinAt (G.labels (pick i)) z.2) :=
      Measurable.of_eval fun i => (measurable_observationLeafSpin _ _).comp measurable_snd
    exact (integral_map hm.aemeasurable (measurable_of_finite taggedSixSignRead).aestronglyMeasurable).symm
  rw [hRead,tiedForkSix_conditionalRankedLaw clock hs hp G pick meets taggedSixSignRead]
  let R := responseScalarRow D
  let a := varianceMap D s
  let b := varianceMap D p
  let c := varianceMap D q
  let mono := clock.1.2.2.2.2.1.monotone
  let sign (σ : Configuration 1) := Paper.spinSign (σ 0)
  let signPair (σ : Configuration 1 × Configuration 1) := sign σ.1 * sign σ.2
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  let P := nativeFuturePairKernelV4 R a b x
  let Q := nativeFuturePairKernelV4 R a c x
  let T := rowTerminalFromV3 R a x
  change (∫ z, (signPair z.1.1 * signPair z.1.2) * signPair z.2 ∂(P.prod Q).prod (T.prod T)) = _
  rw [integral_prod_mul (μ := P.prod Q) (ν := T.prod T) (fun z => signPair z.1 * signPair z.2) signPair,
    integral_prod_mul (μ := P) (ν := Q) signPair signPair]
  have hT : (∫ z, signPair z ∂T.prod T) = (scalarColumnGradient D a (x.2 0)) ^ 2 := by
    rw [integral_prod_mul sign sign]
    have h := scalarTerminal_sign_eq_gradient flow D hN clock a x
    change (∫ z, sign z ∂T) = scalarColumnGradient D a (x.2 0) at h
    rw [h,pow_two]
  have hR := responseScalarRow_admissible D clock
  have hP : (∫ z, signPair z ∂P) = sourceFutureSquare R x.1 a b x.2 sign :=
    nativeFuturePairKernelV4_integral R hR x.1 a b (mono hs) x.2 sign
  have hQ : (∫ z, signPair z ∂Q) = sourceFutureSquare R x.1 a c x.2 sign :=
    nativeFuturePairKernelV4_integral R hR x.1 a c (mono (hs.trans hp)) x.2 sign
  rw [hT,hP,hQ]

theorem taggedSixSign_trueMeets_unordered {D : Trial} {s p q : Level}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (hp : s ≤ p) (hq : s ≤ q) {k : ℕ} (G : OriginalTree k)
    (pick : Fin 6 ↪ Fin k) (meets : ∀ i j, pairMeet G (pick i,pick j) = tiedFourRankMeet s p q i j) :
    let R := responseScalarRow D
    let a := varianceMap D s
    let b := varianceMap D p
    let c := varianceMap D q
    let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
    let sign := fun σ : Configuration 1 => Paper.spinSign (σ 0)
    taggedScalarSpinMoment D G (fun σ => taggedSixSignRead (σ ∘ pick)) =
      ∫ x : RowEntrance 1, (sourceFutureSquare R x.1 a b x.2 sign *
        sourceFutureSquare R x.1 a c x.2 sign) * (scalarColumnGradient D a (x.2 0)) ^ 2 ∂μ := by
  by_cases h : p ≤ q
  · exact taggedSixSign_trueMeets clock flow hN hp h G pick meets
  · dsimp only
    let e : Fin 6 ≃ Fin 6 := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
    let pick' := e.toEmbedding.trans pick
    have hm (i j : Fin 6) : pairMeet G (pick' i,pick' j) = tiedFourRankMeet s q p i j := by
      refine (meets (e i) (e j)).trans ?_
      fin_cases i <;> fin_cases j <;> rfl
    have hs (σ : Fin k → Configuration 1) : taggedSixSignRead (σ ∘ pick) = taggedSixSignRead (σ ∘ pick') := by
      let f (i : Fin 6) := Paper.spinSign (σ (pick i) 0)
      change (f 0 * f 1) * (f 2 * f 3) * (f 4 * f 5) = (f 2 * f 3) * (f 0 * f 1) * (f 4 * f 5)
      ring
    rw [funext hs,taggedSixSign_trueMeets clock flow hN hq (le_of_not_ge h) G pick' hm]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => congrArg (· * scalarColumnGradient D (varianceMap D s) (x.2 0) ^ 2)
      (mul_comm _ _)

end SKUpper.Route
