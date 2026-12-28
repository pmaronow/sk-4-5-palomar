module
public import SKUpper.Route.TaggedTiedFourPairSuffixFubini
public import SKUpper.Route.TaggedTiedFourFirstRankJet
public import SKUpper.Assemblies.III.ScalarColumnFlowBasics
import all SKUpper.Route.TaggedTiedFourPairContinuation
import all SKUpper.Assemblies.III.TaggedLaterV3
import SKUpper.Marked.ComparisonJetMass
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKUpper.Route

open Marked TaggedLaterV3
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3

set_option maxHeartbeats 650000

private theorem tiedFour_pairSuffix_terminalFactor {D : Trial}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    {s t : Level} (hst : s < t) (x : ℝ) :
    let a := varianceMap D s
    let b := varianceMap D t
    let q := fun w => varianceMap D (freeQuantile D w)
    let u := scalarColumnGradient D
    scalarColumnTransition D a b
        (fun y => 2 * u b y * testedChildOnRanks D t y - cdf D t * u b y ^ 3) x =
      2 * u a x - cdf D t * scalarColumnTransition D a b (fun y => u b y ^ 3) x -
      2 * (∫ w in {w | t < freeQuantile D w}, scalarColumnTransition D a b
        (fun y => u b y * tiedFourPairContinuation D b (q w) y) x ∂freeRanks D.s) := by
  intro a b q u
  let R := responseScalarRow D
  let μ := freshEdge R 0 a b (fun _ => x)
  let S := {w | t < freeQuantile D w}
  let ν := (freeRanks D.s).restrict S
  let β := Real.sqrt (scalarSpeed D)
  let c := cdf D t
  let Y := fun ω => edgeField R a (fun _ => x) ω b 0
  let m := u b
  let F := fun z : ℝ × ℝ => tiedFourPairContinuation D b (q z.1) z.2
  let H := fun y => ∫ w, F (w,y) ∂ν
  let G := fun y => 2 * m y - c * m y ^ 3 - 2 * (m y * H y)
  have mono := clock.1.2.2.2.2.1.monotone
  have hab : a ≤ b := mono hst.le
  let _ : IsProbabilityMeasure μ := edgeProb R (responseScalarRow_admissible D clock) 0 a b
    (fun _ => x) hab
  let _ : IsFiniteMeasure (freeRanks D.s) := Marked.freeRanks_finite D
  let _ : IsFiniteMeasure ν := by change IsFiniteMeasure ((freeRanks D.s).restrict S); infer_instance
  have hQ : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  have hq : Measurable q := mono.measurable.comp hQ
  have hS : MeasurableSet S := hQ measurableSet_Ioi
  have hm : Measurable m := tied_gradient_measurable D b
  have hY : Measurable Y := tied_edgeField_measurable D a b x
  have hF : Measurable F := (tiedFourPairContinuation_joint_measurable D b).comp
    ((hq.comp measurable_fst).prodMk measurable_snd)
  have bF (w : ℝ) (hw : w ∈ S) (y : ℝ) : ‖F (w,y)‖ ≤ 1 := by
    have h : b ≤ q w := mono hw.le
    change ‖tiedFourPairContinuation D b (q w) y‖ ≤ 1
    rw [tiedFourPairContinuation,scalarColumnTransition_eq_pinned D b (q w) h]
    apply norm_scalarTransitionExpectation_le
    intro z
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (Paper.norm_parisiGradient_le_one β (imageProfile D) _)
  have bm (y : ℝ) : ‖m y‖ ≤ 1 :=
    Paper.norm_parisiGradient_le_one β (imageProfile D) (b,y)
  have hH : Measurable H :=
    ((hF.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hG : Measurable G :=
    (((measurable_const.mul hm).sub (measurable_const.mul (hm.pow_const 3))).sub
      (measurable_const.mul (hm.mul hH)))
  have eqTest (y : ℝ) : testedChildOnRanks D t y = 1 - H y := rfl
  have term (y : ℝ) : 2 * u b y * testedChildOnRanks D t y - c * u b y ^ 3 = G y := by
    rw [eqTest]
    change 2 * m y * (1 - H y) - c * m y ^ 3 = _
    unfold G
    ring
  let A := fun ω => m (Y ω)
  have hA : Measurable A := hm.comp hY
  have bA (ω : VectorBrownianSample 1) : ‖A ω‖ ≤ 1 := bm (Y ω)
  let B (z : VectorBrownianSample 1 × ℝ) := F (z.2,Y z.1)
  have hB : Measurable B := hF.comp (measurable_snd.prodMk (hY.comp measurable_fst))
  have boundB : ∀ᵐ z ∂μ.prod ν, ‖B z‖ ≤ 1 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hB.norm measurable_const)]
    exact .of_forall fun ω => (ae_restrict_mem hS).mono fun w hw => bF w hw (Y ω)
  have splitH : (∫ w, ∫ ω, A ω * B (ω,w) ∂μ ∂ν) =
      ∫ w in S, scalarColumnTransition D a b
        (fun y => m y * tiedFourPairContinuation D b (q w) y) x ∂freeRanks D.s := by
    apply setIntegral_congr_fun hS
    intro w hw
    have meas : Measurable (fun y => m y * F (w,y)) :=
      hm.mul (hF.comp (measurable_const.prodMk measurable_id))
    exact tiedFourEdgeRead_eq_transition D clock a b hab _ meas x
  have intG : (∫ ω, G (Y ω) ∂μ) =
      2 * (∫ ω, A ω ∂μ) - c * (∫ ω, A ω ^ 3 ∂μ) -
      2 * (∫ w, ∫ ω, A ω * B (ω,w) ∂μ ∂ν) :=
    tiedFour_integrate_pairSuffix μ ν A B c hA hB bA boundB
  have mTower : (∫ ω, A ω ∂μ) = u a x := by
    have he : (∫ ω, A ω ∂μ) = scalarColumnTransition D a b m x :=
      tiedFourEdgeRead_eq_transition D clock a b hab m hm x
    exact he.trans (((flow.2.2 D hN).2 (a : ℝ) (b : ℝ) x a.property.1 hab b.property.2).2.1)
  have mCube : (∫ ω, A ω ^ 3 ∂μ) = scalarColumnTransition D a b (fun y => u b y ^ 3) x :=
    tiedFourEdgeRead_eq_transition D clock a b hab _ (hm.pow_const 3) x
  rw [show (fun y => 2 * u b y * testedChildOnRanks D t y - cdf D t * u b y ^ 3) = G from funext term]
  have hg : (∫ ω, G (Y ω) ∂μ) = scalarColumnTransition D a b G x :=
    tiedFourEdgeRead_eq_transition D clock a b hab G hG x
  rw [← hg,intG,splitH,mTower,mCube]

theorem tiedFourPairContinuation_deriv_eq_allRankRows {D : Trial}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    {s t : Level} (hst : s < t) (x : ℝ) :
    let a := varianceMap D s
    let b := varianceMap D t
    let q := fun w => varianceMap D (freeQuantile D w)
    let u := scalarColumnGradient D
    deriv (tiedFourPairContinuation D a b) x =
      2 * u a x -
      cdf D t * scalarColumnTransition D a b (fun y => u b y ^ 3) x -
      2 * (∫ w in {w | t < freeQuantile D w}, scalarColumnTransition D a b
        (fun y => u b y * tiedFourPairContinuation D b (q w) y) x ∂freeRanks D.s) -
      cdf D s * u a x * tiedFourPairContinuation D a b x -
      ∫ w in {w | s < freeQuantile D w ∧ freeQuantile D w < t},
        scalarColumnTransition D a (q w) (fun y =>
          u (q w) y * tiedFourPairContinuation D (q w) b y) x ∂freeRanks D.s := by
  have eq := tiedFourPairContinuation_deriv_eq_rankRows clock flow hN hst x
  have tail := tiedFour_pairSuffix_terminalFactor clock flow hN hst x
  dsimp only at eq tail ⊢
  rw [eq,tail]

end SKUpper.Route
