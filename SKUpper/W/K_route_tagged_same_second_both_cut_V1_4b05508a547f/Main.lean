module
public import SKUpper.Route.TaggedSingleChildFreshCut
public import SKUpper.Route.TaggedSingleChildSameSeparate
public import SKUpper.Route.TaggedTiedFourRankedProduct
public import SKUpper.Route.TaggedSingleChildSameRoster
public import SKUpper.Assemblies.III.RouteTiedTaggedSame
public import SKUpper.Assemblies.III.RouteTiedTaggedDegrees
public import SKUpper.Route.TaggedMixedChildStructural
import all SKUpper.Route.TaggedSingleChildSameOld
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Route.TaggedMixedChildCommon
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate
import SKUpper.Statements.III.PhysicalColumnScalarFlow
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import SKUpper.MarkedAdapters.NativeCanonicalGraftKernelsV4
import SKUpper.W.K_III_5_6a_713bb0d07b44.Main
import SKUpper.W.K_III_5_6b_57e178f1ca88.Main
import SKUpper.W.K_III_5_6c_40284eac4ef8.Main

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators Classical

namespace SKUpper.Route

open Marked TaggedLaterV3
open private meet_vertex atVertex through from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private addressMeet_comm from SKUpper.Route.TaggedMixedChildCommon
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

instance addressChoice_measurableSingletonClass (v : ℕ) :
    MeasurableSingletonClass (AddressChoice v) where
  measurableSet_singleton x := by
    cases x with
    | inl i => exact measurableSet_structural i
    | inr q =>
      rw [measurableSet_sum_iff]
      refine ⟨?_, ?_⟩
      · have h : (Sum.inl : Fin (v+1) → AddressChoice v) ⁻¹' ({Sum.inr q} : Set (AddressChoice v)) = ∅ := by
          ext a
          simp
        rw [h]
        exact MeasurableSet.empty
      · have h : (Sum.inr : Fin (v+1) × ℝ → AddressChoice v) ⁻¹' ({Sum.inr q} : Set (AddressChoice v)) = {q} := by
          ext a
          simp
        rw [h]
        exact measurableSet_singleton q

theorem roster_apply {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let q := U.keep.vertex (singleTaggedVertex A)
    ∃ e : Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T q},
      ∀ i, onAncestry T (e i).1 (T.terminal i) :=
  singleSameFirst_childRoster A hp

theorem sFS_sameCut {m : ℕ} (R : CascadeRow m) (g : Couplings m) (r : Level)
    (x : Fin m → ℝ) (K : Configuration m → ℝ) :
    sourceFutureSquare R g r r x K = (sourceConditionalMean R g r x K)^2 := by
  simp [sourceFutureSquare, edgeField_self]

theorem ite_integral_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] (μ : Measure α) (a : α) (f : α → ℝ) :
    (∫ x, (if x = a then f x else 0) ∂μ) = μ.real {a} * f a := by
  have h : (fun x => if x = a then f x else 0) = ({a} : Set α).indicator f := by
    funext x
    by_cases hx : x = a
    · subst hx
      simp
    · simp [hx]
  rw [h, integral_indicator (measurableSet_singleton a), Measure.restrict_singleton,
    integral_smul_measure, integral_dirac]
  simp [Measure.real, smul_eq_mul]

theorem both_cut_formula {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] (ν : Measure α) (a : α) (f : α → α → ℝ) :
    (∫ b, (if b = a then (∫ c, (if c = a then f b c else 0) ∂ν) else 0) ∂ν) =
      ν.real {a} * (ν.real {a} * f a a) := by
  rw [ite_integral_singleton, ite_integral_singleton]

theorem structural_mass {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hpI : p ∈ physicalInterior) :
    (addressRankMeasure D (A.val.first.same (.inl (singleTaggedVertex A))).after.skeleton).real
      {Sum.inl ((A.val.first.same (.inl (singleTaggedVertex A))).keep.vertex (singleTaggedVertex A))}
      = 3 * cdf D p := by
  have hp1 : p < (1 : Level) := hpI.2
  have hFork := singleSameFirst_contact A hp1
  have ht : ((A.val.first.same (.inl (singleTaggedVertex A))).after.skeleton).level
      ((A.val.first.same (.inl (singleTaggedVertex A))).keep.vertex (singleTaggedVertex A)) = p :=
    hFork.level
  have h4 : outgoingCount (A.val.first.same (.inl (singleTaggedVertex A))).after.skeleton
      ((A.val.first.same (.inl (singleTaggedVertex A))).keep.vertex (singleTaggedVertex A)) = 4 :=
    (structuralSame_degree A.val.first A.val.firstGeometry (singleTaggedVertex A)
      ((singleTaggedVertex_level A).trans_lt hp1)).trans
      (congrArg (· + 2) (singleTaggedVertex_degree A hpI))
  rw [addressRankMeasure_structural_singleton, h4, ht]
  norm_num

theorem sep_value_eq (D : Trial) (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (p r s : Level)
    (hr : r = p) (hs : s = p) :
    (∫ x : RowEntrance 1,
        (sourceFutureSquare (responseScalarRow D) x.1 (varianceMap D p) (varianceMap D r) x.2
            (fun σ : Configuration 1 => Paper.spinSign (σ 0)) *
          sourceFutureSquare (responseScalarRow D) x.1 (varianceMap D p) (varianceMap D s) x.2
            (fun σ : Configuration 1 => Paper.spinSign (σ 0))) *
        (scalarColumnGradient D (varianceMap D p) (x.2 0)) ^ 2
      ∂(rowFieldEndpointV3 (responseScalarRow D) 0 (varianceMap D p) ∘ₘ
          rootEntranceLaw (responseScalarRow D))) =
      scalarColumnTransition D 0 (varianceMap D p)
        (fun x => scalarColumnGradient D (varianceMap D p) x ^ 6) 0 := by
  subst r
  subst s
  have hR := responseScalarRow_admissible D clock
  have hcm (x : RowEntrance 1) :
      sourceConditionalMean (responseScalarRow D) x.1 (varianceMap D p) x.2
        (fun σ : Configuration 1 => Paper.spinSign (σ 0)) =
        scalarColumnGradient D (varianceMap D p) (x.2 0) := by
    rw [sourceConditionalMean_eq_terminalV4 (responseScalarRow D) hR (varianceMap D p) x.1 x.2]
    exact scalarTerminal_sign_eq_gradient flow D hN clock (varianceMap D p) x
  have hint (x : RowEntrance 1) :
      (sourceFutureSquare (responseScalarRow D) x.1 (varianceMap D p) (varianceMap D p) x.2
          (fun σ : Configuration 1 => Paper.spinSign (σ 0)) *
        sourceFutureSquare (responseScalarRow D) x.1 (varianceMap D p) (varianceMap D p) x.2
          (fun σ : Configuration 1 => Paper.spinSign (σ 0))) *
        (scalarColumnGradient D (varianceMap D p) (x.2 0)) ^ 2 =
        scalarColumnGradient D (varianceMap D p) (x.2 0) ^ 6 := by
    simp only [sFS_sameCut, hcm]
    ring
  refine (integral_congr_ae (Filter.Eventually.of_forall hint)).trans ?_
  have hv : Measurable (fun y : ℝ => scalarColumnGradient D (varianceMap D p) y ^ 6) :=
    ((Paper.continuous_parisiGradient _ _).comp (continuous_const.prodMk continuous_id)).measurable.pow_const _
  have hfun : (∫ x : RowEntrance 1,
        scalarColumnGradient D (varianceMap D p) (x.2 0) ^ 6
          ∂(rowFieldEndpointV3 (responseScalarRow D) 0 (varianceMap D p) ∘ₘ
            rootEntranceLaw (responseScalarRow D))) =
      ∫ x : RowEntrance 1, (fun y : ℝ => scalarColumnGradient D (varianceMap D p) y ^ 6) (scalarField x)
          ∂(rowFieldEndpointV3 (responseScalarRow D) 0 (varianceMap D p) ∘ₘ
            rootEntranceLaw (responseScalarRow D)) := rfl
  rw [hfun, ← integral_map scalarField_measurable.aemeasurable hv.aestronglyMeasurable,
    scalarRootField_map D clock (varianceMap D p),
    scalarTransitionKernel_expectation D clock.1.2.2.1 0 (varianceMap D p)
      (varianceMap D p).property.1 _ hv]
  rfl

theorem both_cut_main {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hpI : p ∈ physicalInterior)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) :
    singleSameSecondBothCutIntegral A =
      9 * cdf D p ^ 2 * scalarColumnTransition D 0 (varianceMap D p)
        (fun x => scalarColumnGradient D (varianceMap D p) x ^ 6) 0 := by
  have hp1 : p < (1 : Level) := hpI.2
  have hR := roster_apply A hpI
  have hFork := singleSameFirst_contact A hp1
  set u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A)) with hu
  set U := u.apply A.val.first with hU
  set T := U.after.skeleton with hT
  set t := U.keep.vertex (singleTaggedVertex A) with ht_def
  have ht : T.level t = p := hFork.level
  have hcA : choiceAddress D T (.inl t) = (t, p) := Prod.ext rfl ht
  have hthrough (i : Fin U.arity) : through T t (T.terminal i, 1) :=
    ⟨hFork.descends i, (T.level t).property.2⟩
  have hAt : atVertex T t = (t, p) := Prod.ext rfl ht
  have hmeetI (i : Fin U.arity) : addressMeet T (T.terminal i, 1) (t, p) = p := by
    have hleg : legalAddress T (T.terminal i, 1) := Or.inl (T.ends i).symm
    rw [← hAt, addressMeet_comm]
    exact ((meet_vertex T t hleg).2 (hthrough i)).trans ht
  have hr : addressMeet T (T.terminal (singleSameFirstLabels A 0), 1)
      (choiceAddress D T (.inl t)) = p := by
    rw [hcA]
    exact hmeetI _
  have hs : addressMeet T (T.terminal (singleSameFirstLabels A 1), 1)
      (choiceAddress D T (.inl t)) = p := by
    rw [hcA]
    exact hmeetI _
  have hmass : (addressRankMeasure D T).real {Sum.inl t} = 3 * cdf D p :=
    structural_mass A hpI
  have hS := singleSameSecondSeparate_atTag_of_placements A hpI clock flow hN
    (singleSameFirstLabels A) (Classical.choose hR) (Classical.choose_spec hR)
    (.inl t) (.inl t) trivial trivial (Or.inl hcA) (Or.inl hcA)
    (hr.trans hs.symm).le
  have hpay : singleSameSecondPayoff A (.separate (.inl t) (.inl t)) =
      scalarColumnTransition D 0 (varianceMap D p)
        (fun x => scalarColumnGradient D (varianceMap D p) x ^ 6) 0 := by
    have hX : singleSameSecondPayoff A (.separate (.inl t) (.inl t)) =
        scalarPairMoment D (A.val.summand (.same (.inl (singleTaggedVertex A)))
          (.separate (.inl t) (.inl t))) 0 1 {0,1,2} := if_pos hS.1
    rw [hX]
    exact hS.2.trans (sep_value_eq D flow hN clock p _ _ hr hs)
  calc singleSameSecondBothCutIntegral A
      = (addressRankMeasure D T).real {Sum.inl t} *
          ((addressRankMeasure D T).real {Sum.inl t} *
            singleSameSecondPayoff A (.separate (.inl t) (.inl t))) :=
        both_cut_formula (addressRankMeasure D T) (Sum.inl t)
          (fun b c => singleSameSecondPayoff A (.separate b c))
    _ = 9 * cdf D p ^ 2 * scalarColumnTransition D 0 (varianceMap D p)
          (fun x => scalarColumnGradient D (varianceMap D p) x ^ 6) 0 := by
      rw [hmass, hpay]
      ring

end SKUpper.Route

public theorem SKUpper.W.K_route_tagged_same_second_both_cut_V1_4b05508a547f.main : SKUpper.Route.SingleTaggedSameSecondBothCutV1Statement := by
  intro D K tag htag hD p hp A
  have clock : SKUpper.VarianceClockGeometry D ∧ SKUpper.VarianceClockMassTransport D := by
    have h := SKUpper.Marked.trialVarianceTransportV4 D K tag hD
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact h
    | middle => exact h
  have forward : SKUpper.PhysicalColumnScalarForwardStatement :=
    SKUpper.W.K_III_5_6a_713bb0d07b44.main
  have backward : SKUpper.PhysicalColumnScalarBackwardJetsStatement :=
    (show SKUpper.PhysicalColumnScalarForwardStatement →
        SKUpper.PhysicalColumnScalarBackwardJetsStatement from
      SKUpper.W.K_III_5_6b_57e178f1ca88.main) forward
  have gradientSquare : SKUpper.PhysicalColumnScalarGradientSquareStatement :=
    (show SKUpper.PhysicalColumnScalarForwardStatement →
        SKUpper.PhysicalColumnScalarGradientSquareStatement from
      SKUpper.W.K_III_5_6c_40284eac4ef8.main) forward
  have flow : SKUpper.PhysicalColumnScalarFlowProductStatement :=
    ⟨forward, backward, gradientSquare⟩
  exact SKUpper.Route.both_cut_main A hp.2 clock flow hD.2.1
