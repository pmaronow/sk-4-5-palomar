module
public import SKUpper.Route.TaggedTiedFourChildEndpoint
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

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

def tiedFourStemEndpointRead (D : Trial) (a b q : Level) (x : ℝ) : ℝ :=
  let R := responseScalarRow D
  let Y := fun w t => edgeField R a (fun _ => x) w t 0
  ∫ w, scalarColumnGradient D q (Y w q) * scalarColumnGradient D b (Y w b)^2
    ∂freshEdge R 0 a b (fun _ => x)

def tiedFourFarEndpointRead (D : Trial) (a b q : Level) (x : ℝ) : ℝ :=
  tiedFourEdgeRead D a b (fun y =>
    scalarColumnGradient D b y * tiedFourPairContinuation D b q y) x

def tiedFourTwoLeafEndpointRead {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (root split : Fin (v+1)) (x : ℝ) : AddressChoice v → ℝ :=
  let a := varianceMap D (T.level root)
  let b := varianceMap D (T.level split)
  let G := scalarColumnGradient D b
  fun
  | .inl i => if i = split then scalarColumnTransition D a b (fun y => G y ^ 3) x else 0
  | .inr (i,w) =>
    let q := varianceMap D (freeQuantile D w)
    if i = split then tiedFourStemEndpointRead D a b q x else tiedFourFarEndpointRead D a b q x

private theorem tiedFourStemEndpointRead_measurable (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) (hab : a ≤ b) (x : ℝ) :
    Measurable (fun q : Level => tiedFourStemEndpointRead D a b q x) := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D clock
  let P := freshEdge R 0 a b (fun _ => x)
  let _ : IsProbabilityMeasure P := edgeProb R hR 0 a b (fun _ => x) hab
  let Field (z : Level × VectorBrownianSample 1) := edgeField R a (fun _ => x) z.2 z.1 0
  have hc (i : Fin 1) : Measurable (R.clock i) := ((hR.2.2.2 i).2.1).measurable
  have args : Measurable (fun z : Level × VectorBrownianSample 1 =>
      (a,(fun _ : Fin 1 => x),z.2,z.1)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  have hY : Measurable Field :=
    (measurable_pi_apply 0).comp ((measurable_edgeField R hc).comp args)
  have hU : Measurable (fun z : Level × VectorBrownianSample 1 =>
      scalarColumnGradient D z.1 (Field z)) :=
    (Paper.continuous_parisiGradient _ _).measurable.comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk hY)
  have hB : Measurable (fun z : Level × VectorBrownianSample 1 =>
      scalarColumnGradient D b (Field (b,z.2))^2) :=
    ((tied_gradient_measurable D b).comp
      (hY.comp (measurable_const.prodMk measurable_snd))).pow_const 2
  exact ((hU.mul hB).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

private theorem tiedFourFarEndpointRead_measurable (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) (hab : a ≤ b) (x : ℝ) :
    Measurable (fun q : Level => tiedFourFarEndpointRead D a b q x) := by
  let R := responseScalarRow D
  let P := freshEdge R 0 a b (fun _ => x)
  let _ : IsProbabilityMeasure P :=
    edgeProb R (responseScalarRow_admissible D clock) 0 a b (fun _ => x) hab
  let Y := fun w => edgeField R a (fun _ => x) w b 0
  have hY : Measurable Y := tied_edgeField_measurable D a b x
  have hR : Measurable (fun z : Level × VectorBrownianSample 1 =>
      tiedFourPairContinuation D b z.1 (Y z.2)) :=
    (tiedFourPairContinuation_joint_measurable D b).comp
      (measurable_fst.prodMk (hY.comp measurable_snd))
  have hU : Measurable (fun z : Level × VectorBrownianSample 1 => scalarColumnGradient D b (Y z.2)) :=
    (tied_gradient_measurable D b).comp (hY.comp measurable_snd)
  exact ((hU.mul hR).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

private theorem tiedFourPairContinuation_norm_le_one (D : Trial) (a b : Level) (x : ℝ) :
    ‖tiedFourPairContinuation D a b x‖ ≤ 1 := by
  by_cases h : (a : ℝ) ≤ (b : ℝ)
  · rw [tiedFourPairContinuation,scalarColumnTransition_eq_pinned D a b h]
    apply norm_scalarTransitionExpectation_le
    intro y
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _)
      (Paper.norm_parisiGradient_le_one (Real.sqrt (scalarSpeed D)) (imageProfile D) (b,y))
  · unfold tiedFourPairContinuation scalarColumnTransition
    simp [projIcc_val,h]

private theorem tiedFourTwoLeafEndpointRead_integrable (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    {v k : ℕ} (T : MarkedSkeleton v k) (root split : Fin (v+1))
    (ordered : T.level root ≤ T.level split) (x : ℝ) :
    Integrable (tiedFourTwoLeafEndpointRead D T root split x) (addressRankMeasure D T) := by
  let a := varianceMap D (T.level root)
  let b := varianceMap D (T.level split)
  let F := tiedFourTwoLeafEndpointRead D T root split x
  let mono := clock.1.2.2.2.2.1.monotone
  have hab : a ≤ b := mono ordered
  have hq : Measurable (fun w => varianceMap D (freeQuantile D w)) := mono.measurable.comp
    (parisiFreeQuantile_measurable D.profile.val D.s)
  have hF : Measurable F := by
    apply measurable_fun_sum
    · exact measurable_of_finite _
    · change Measurable (fun z : Fin (v+1) × ℝ => if z.1 = split then
        tiedFourStemEndpointRead D a b (varianceMap D (freeQuantile D z.2)) x else
        tiedFourFarEndpointRead D a b (varianceMap D (freeQuantile D z.2)) x)
      exact Measurable.ite (measurable_fst (measurableSet_singleton _))
        ((tiedFourStemEndpointRead_measurable D clock a b hab x).comp (hq.comp measurable_snd))
        ((tiedFourFarEndpointRead_measurable D clock a b hab x).comp (hq.comp measurable_snd))
  let _ := Marked.finite_addressRankMeasure D T
  let R := responseScalarRow D
  let P := freshEdge R 0 a b (fun _ => x)
  let _ : IsProbabilityMeasure P :=
    edgeProb R (responseScalarRow_admissible D clock) 0 a b (fun _ => x) hab
  let field (w : VectorBrownianSample 1) (q : Level) := edgeField R a (fun _ => x) w q 0
  have uBound (q : Level) (y : ℝ) : ‖scalarColumnGradient D q y‖ ≤ 1 :=
    Paper.norm_parisiGradient_le_one (Real.sqrt (scalarSpeed D)) (imageProfile D) (q,y)
  refine Integrable.of_bound hF.aestronglyMeasurable 1 (.of_forall ?_)
  rintro (i|⟨i,w⟩)
  · by_cases hi : i = split
    · simp only [tiedFourTwoLeafEndpointRead,hi,ite_true]
      rw [scalarColumnTransition_eq_pinned D a b hab]
      apply norm_scalarTransitionExpectation_le
      intro y
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (uBound b y)
    · simp [tiedFourTwoLeafEndpointRead,hi]
  · let q := varianceMap D (freeQuantile D w)
    by_cases hi : i = split
    · simp only [tiedFourTwoLeafEndpointRead,hi,ite_true]
      let g (ω : VectorBrownianSample 1) :=
        scalarColumnGradient D q (field ω q) * scalarColumnGradient D b (field ω b)^2
      change ‖∫ ω, g ω ∂P‖ ≤ 1
      simpa only [probReal_univ,one_mul] using
        norm_integral_le_of_norm_le_const (μ := P) (f := g) (C := 1)
          (.of_forall fun ω => by
            dsimp only [g]
            rw [norm_mul,norm_pow]
            have hb := pow_le_one₀ (norm_nonneg _) (uBound b (field ω b)) (n := 2)
            exact (mul_le_mul (uBound q _) hb (pow_nonneg (norm_nonneg _) 2) zero_le_one).trans_eq
              (one_mul 1))
    · simp only [tiedFourTwoLeafEndpointRead,hi,ite_false]
      let g (ω : VectorBrownianSample 1) :=
        scalarColumnGradient D b (field ω b) * tiedFourPairContinuation D b q (field ω b)
      change ‖∫ ω, g ω ∂P‖ ≤ 1
      simpa only [probReal_univ,one_mul] using
        norm_integral_le_of_norm_le_const (μ := P) (f := g) (C := 1)
          (.of_forall fun ω => by
            dsimp only [g]
            rw [norm_mul]
            exact (mul_le_mul (uBound b _) (tiedFourPairContinuation_norm_le_one D b q _)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem tiedFour_twoLeafChild_centeredNativeEndpoint {D : Trial}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    {v k : ℕ} (T : MarkedSkeleton v k) (root split : Fin (v+1)) (l r : Fin k)
    (child : TiedFourTwoLeafChild T root split l r)
    (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ T.level split) (x : ℝ) :
    let s := T.level root
    let a := varianceMap D s
    let b := varianceMap D (T.level split)
    let u := scalarColumnGradient D
    (∑ i : Fin k, if onAncestry T split (T.terminal i) then u a x else 0) -
      (∫ z in tiedFourChildRankCone D T split, tiedFourTwoLeafEndpointRead D T root split x z
        ∂addressRankMeasure D T) -
      cdf D s * u a x * tiedFourPairContinuation D a b x =
      deriv (tiedFourPairContinuation D a b) x := by
  intro s a b u
  let t := T.level split
  have hst : s < t := by
    have h := (T.parentEarlier split child.split_nonroot).2
    rwa [child.split_parent] at h
  have mono := clock.1.2.2.2.2.1.monotone
  have hab : a ≤ b := mono hst.le
  have hq : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  have hS : MeasurableSet {w | s < freeQuantile D w ∧ freeQuantile D w < t} :=
    hq (measurableSet_Ioo : MeasurableSet (Ioo s t))
  have hFuture : MeasurableSet {w | t < freeQuantile D w} := hq measurableSet_Ioi
  apply tiedFour_twoLeafChild_centeredEndpoint_of_sections clock flow hN T root split l r child hatom x
    (tiedFourTwoLeafEndpointRead D T root split x)
    (tiedFourTwoLeafEndpointRead_integrable D clock T root split hst.le x).integrableOn
  · simp [tiedFourTwoLeafEndpointRead]
  · filter_upwards [ae_restrict_mem hS] with w hw
    have h := tiedFour_pairEdge_tower D clock a (varianceMap D (freeQuantile D w)) b
      (mono hw.1.le) (mono hw.2.le) x
    simpa only [tiedFourTwoLeafEndpointRead,ite_true,tiedFourStemEndpointRead] using h
  · dsimp only
    intro i _hi
    have hne : T.terminal i ≠ split := fun e =>
      child.split_below_terminal.ne ((congrArg T.level e).symm.trans (T.ends i))
    filter_upwards [ae_restrict_mem hFuture] with w _hw
    have hm : Measurable (fun y => scalarColumnGradient D b y *
        tiedFourPairContinuation D b (varianceMap D (freeQuantile D w)) y) :=
      (tied_gradient_measurable D b).mul ((tiedFourPairContinuation_joint_measurable D b).comp
        (measurable_const.prodMk measurable_id))
    change tiedFourTwoLeafEndpointRead D T root split x (.inr (T.terminal i,w)) =
      scalarColumnTransition D a b (fun y => scalarColumnGradient D b y *
        tiedFourPairContinuation D b (varianceMap D (freeQuantile D w)) y) x
    simpa only [tiedFourTwoLeafEndpointRead,ite_eq_right hne,tiedFourFarEndpointRead] using
      tiedFourEdgeRead_eq_transition D clock a b hab _ hm x

end SKUpper.Route
