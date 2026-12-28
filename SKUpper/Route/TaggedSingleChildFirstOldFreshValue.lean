module
public import SKUpper.Route.TaggedSingleChildFirstOldFresh
public import SKUpper.Route.TaggedSingleChildFirstOldFreshGeometry
public import SKUpper.Route.TaggedSingleChildSameScalar
public import SKUpper.Route.TaggedMixedChildEvaluation
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Route.TaggedMixedChildCutValue
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import SKUpper.Assemblies.III.ScalarColumnFlowBasics
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKUpper.Route
open private taggedClock freeMeasure_atomless from SKUpper.Assemblies.III.TaggedLaterV3
open private sectionFive_positive_time from SKUpper.Assemblies.III.TaggedDisconnectedV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem taggedMixedCutValue_eq_scalarDerivative {D : Trial} (p : Level)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) :
    let a := varianceMap D p
    taggedMixedCutValue D p =
      2 * scalarColumnTransition D 0 a (fun x => deriv (scalarColumnGradient D a) x ^ 2) 0 := by
  intro a
  let f := fun y => deriv (scalarColumnGradient D a) y ^ 2
  have hf : Measurable f := by
    simp only [f,scalarColumnGradient_deriv]
    exact (((Paper.continuous_parisiHessian_all _ _).comp
      (continuous_const.prodMk continuous_id)).measurable.pow_const 2)
  unfold taggedMixedCutValue
  congr 1
  have h : (∫ g, ∫ x, taggedNativeRetainedChildCorrection D g p x ^ 2
      ∂edgeEndpoint (responseScalarRow D) g 0 a 0 ∂rowRoot (responseScalarRow D)) =
      ∫ g, ∫ x, f (x 0) ∂edgeEndpoint (responseScalarRow D) g 0 a 0
      ∂rowRoot (responseScalarRow D) := by
    apply integral_congr_ae
    exact .of_forall fun g => integral_congr_ae (.of_forall fun x =>
      congrArg (· ^ (2 : ℕ)) (taggedNativeRetainedChildCorrection_eq_deriv D clock flow hN g p x))
  rw [h]
  exact taggedScalarPrefixIntegral_eq_transition D clock a f hf

theorem singleTaggedFirstOldFreshAtCut_of_pairScore
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (flow : PhysicalColumnScalarFlowProductStatement) (variance : VarianceMapTransportStatement)
    (pairScore : TaggedTwoOccupiedChildScoreStatement) : SingleTaggedFirstOldFreshAtCutV1Statement := by
  intro D K tag htag dom p hp A i a v
  let q₀ := singleTaggedVertex A
  let b : AddressChoice A.val.base.vertices := .inl q₀
  let j := Fin.rev i
  have hij : i ≠ j := by fin_cases i <;> decide
  let u : A.val.FirstChoice := .oldFresh i b
  let U := u.apply A.val.first
  let B := A.val.second u
  let q := U.keep.vertex q₀
  let T := U.after.skeleton
  let c := T.terminal (U.keep.spin j)
  let d := T.terminal U.second
  obtain ⟨hq,hLevel⟩ := singleFirstOldFresh_keepsCut A i b trivial
  have hSet : T.level q = p := hLevel
  have hs : T.level q ∈ physicalInterior := hSet.symm ▸ hp.2
  have hAtom : freeMeasure D {T.level q} = 0 := hSet.symm ▸ freeMeasure_atomless source htag dom p
  have hρ := sectionFive_positive_time dom
  have hF : atOriginalTag U.after (U.first,U.second) p :=
    (singleTaggedFirstOldFresh_iff A hp.2 i j hij b trivial).2
      (Or.inl (Prod.ext rfl (singleTaggedVertex_level A)))
  obtain ⟨hc,hd,hcd,hC,hD⟩ := singleFirstOldFreshAtCut_retainedArms A hp.2 i j
  have hne : U.keep.spin j ≠ U.second := fun eq => hcd (congrArg T.terminal eq)
  have hTrue : atOriginalTag U.after (U.keep.spin j,U.second) (T.level q) :=
    (taggedRetainedPair_atCut_iff B (A.val.secondGeometry u) (U.keep.spin j) U.second hne q hq hs).2
      ⟨c,hc,d,hd,hcd,(hC _).2 rfl,(hD _).2 rfl⟩
  let F (s : Level) := withinMoveIntegral (D := D) U.after (fun w =>
    taggedSecondFourSpin D (w.apply B) (U.keep.spin j) U.second s)
  have val : F p = taggedMixedCutValue D p := calc
    _ = F (T.level q) := congrArg F hSet.symm
    _ = (if atOriginalTag U.after (U.keep.spin j,U.second) (T.level q) then
        taggedMixedCutValue D (T.level q) else 0) :=
      taggedFourthMoment_eq_mixedCutValue pairScore hρ B (A.val.secondGeometry u)
        (U.keep.spin j) U.second hne q hq hs hAtom
    _ = taggedMixedCutValue D (T.level q) := ite_eq_left hTrue
    _ = _ := congrArg (taggedMixedCutValue D) hSet
  change (if atOriginalTag U.after (U.first,U.second) p then
    TaggedEarlierV3.restrictedSecondMoment A.val 0 1 p u else 0) = _
  rw [ite_eq_left hF,singleFirstOldFresh_second_eq_withinMove A hp.2 i j hij b trivial]
  exact val.trans (taggedMixedCutValue_eq_scalarDerivative p (taggedClock variance htag dom) flow dom.2.1)

theorem singleTaggedOldFreshRows_of_pairScore
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (flow : PhysicalColumnScalarFlowProductStatement) (variance : VarianceMapTransportStatement)
    (pairScore : TaggedTwoOccupiedChildScoreStatement) : SingleTaggedOldFreshRowsV1Statement :=
  singleTaggedOldFreshRows_of_cut source
    (singleTaggedFirstOldFreshAtCut_of_pairScore source flow variance pairScore)

end SKUpper.Route
