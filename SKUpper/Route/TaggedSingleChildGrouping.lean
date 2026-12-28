module
public import SKUpper.Route.TaggedSingleChildOld
public import SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.TaggedLaterV3
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativeFollowup FourPapersCommon
open scoped BigOperators Classical BoundedContinuousFunction

namespace SKUpper.Route
open TaggedLaterV3
open private taggedClock actualChildJets scalarTransition_at_levels
  from SKUpper.Assemblies.III.TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

def taggedSingleFirstRead {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (u : A.val.FirstChoice) : ℝ :=
  let U := u.apply A.val.first
  if atOriginalTag U.after (U.first,U.second) p then
    TaggedEarlierV3.restrictedSecondMoment A.val 0 1 p u else 0

def singleOldFreshTrace (D : Trial) (p : Level) (x : ℝ) : ℝ :=
  4 * cdf D p * deriv (scalarColumnGradient D (varianceMap D p)) x ^ 2

def singleSeparateTrace (D : Trial) (p : Level) (x : ℝ) : ℝ :=
  let c := cdf D p
  let u := scalarColumnGradient D (varianceMap D p) x
  let v := deriv (scalarColumnGradient D (varianceMap D p)) x
  let f := 1 - testedChildOnRanks D p x
  let df := -deriv (testedChildOnRanks D p) x
  4 * df ^ 2 + 4 * c * (4 * df * v * u + 2 * f * v ^ 2) + 12 * c ^ 2 * v ^ 2 * u ^ 2

def singleSameTrace (D : Trial) (p : Level) (x : ℝ) : ℝ :=
  let c := cdf D p
  let u := scalarColumnGradient D (varianceMap D p) x
  let v := deriv (scalarColumnGradient D (varianceMap D p)) x
  12 * c ^ 2 * v ^ 2 * u ^ 2

def SingleTaggedOldFreshRowsV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : singleForkAppendsChoice D p,
        (∑ i : Fin 2, ∫ a, taggedSingleFirstRead A (.oldFresh i a)
          ∂addressRankMeasure D A.val.base.skeleton) =
        scalarColumnTransition D 0 (varianceMap D p) (singleOldFreshTrace D p) 0

def SingleTaggedSeparateRowsV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : singleForkAppendsChoice D p,
        (∫ a, (∫ b, taggedSingleFirstRead A (.separate a b)
          ∂addressRankMeasure D A.val.base.skeleton) ∂addressRankMeasure D A.val.base.skeleton) =
        scalarColumnTransition D 0 (varianceMap D p) (singleSeparateTrace D p) 0

def SingleTaggedSameRowsV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : singleForkAppendsChoice D p,
        (∫ a, cdf D (choiceAddress D A.val.base.skeleton a).2 * taggedSingleFirstRead A (.same a)
          ∂addressRankMeasure D A.val.base.skeleton) =
        scalarColumnTransition D 0 (varianceMap D p) (singleSameTrace D p) 0

private theorem singleTraces_pointwise (D : Trial) (p : Level) (x : ℝ) :
    twoChildTrace D p x = -2 * singleOldFreshTrace D p x +
      singleSeparateTrace D p x + singleSameTrace D p x := by
  simp [twoChildTrace,childJetAt,childPairCoefficient,childProductCoefficients,
    singleOldFreshTrace,singleSeparateTrace,singleSameTrace]
  ring

private def jetBCF (D : Trial) (p : Level) (j : ℕ) : ℝ →ᵇ ℝ :=
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let q := varianceMap D p
  let B := ‖Paper.bcfSpatialDerivative (Paper.parisiGradientBCF β μ) j‖
  BoundedContinuousFunction.mkOfBound
    ⟨FRSB.parisiSpatialJet β μ (j+1) q,
      (FRSB.continuous_parisiSpatialJet_succ β μ j).comp (continuous_const.prodMk continuous_id)⟩
    (2*B) (fun x y => (dist_le_norm_add_norm _ _).trans
      ((add_le_add (FRSB.norm_parisiSpatialJet_succ_le β μ j q x)
        (FRSB.norm_parisiSpatialJet_succ_le β μ j q y)).trans_eq (by ring)))

private theorem singleTraces_bounded (flow : PhysicalColumnScalarFlowProductStatement)
    {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (p : Level) :
    ∃ A B C : ℝ →ᵇ ℝ, singleOldFreshTrace D p = A ∧ singleSeparateTrace D p = B ∧ singleSameTrace D p = C := by
  let u := jetBCF D p 0
  let v := jetBCF D p 1
  let w := jetBCF D p 2
  let c : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ (cdf D p)
  let f : ℝ →ᵇ ℝ := 1 - (v + c * u ^ 2)
  let df : ℝ →ᵇ ℝ := -(w + 2*c*u*v)
  have hU (x : ℝ) : u x = scalarColumnGradient D (varianceMap D p) x := by
    change FRSB.parisiSpatialJet _ _ (0 + 1) _ x = _
    rw [Nat.zero_add,FRSB.parisiSpatialJet_one]
    rfl
  have hV (x : ℝ) : v x = deriv (scalarColumnGradient D (varianceMap D p)) x := by
    have hv := FRSB.hasDerivAt_parisiSpatialJet_succ (Real.sqrt (scalarSpeed D)) (imageProfile D) 0 (varianceMap D p) x
    rw [← funext hU]
    exact hv.deriv.symm
  have hW (x : ℝ) : w x = deriv (deriv (scalarColumnGradient D (varianceMap D p))) x := by
    have hv := FRSB.hasDerivAt_parisiSpatialJet_succ (Real.sqrt (scalarSpeed D)) (imageProfile D) 1 (varianceMap D p) x
    rw [← funext hV]
    exact hv.deriv.symm
  have hT (x : ℝ) := congrArg Prod.fst (actualChildJets flow hN clock p x).1
  have hDT (x : ℝ) := congrArg Prod.snd (actualChildJets flow hN clock p x).1
  refine ⟨4*c*v^2, 4*df^2 + 4*c*(4*df*v*u+2*f*v^2) + 12*c^2*v^2*u^2,
    12*c^2*v^2*u^2, ?_, ?_, ?_⟩
  all_goals
    funext x
    simp [singleOldFreshTrace,singleSeparateTrace,singleSameTrace,c,f,df,hU,hV,hW,
      show testedChildOnRanks D p x = _ from hT x,
      show deriv (testedChildOnRanks D p) x = _ from hDT x]

private theorem transition_singleTraces (flow : PhysicalColumnScalarFlowProductStatement)
    {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (p : Level) :
    scalarColumnTransition D 0 (varianceMap D p) (twoChildTrace D p) 0 =
      -2 * scalarColumnTransition D 0 (varianceMap D p) (singleOldFreshTrace D p) 0 +
      scalarColumnTransition D 0 (varianceMap D p) (singleSeparateTrace D p) 0 +
      scalarColumnTransition D 0 (varianceMap D p) (singleSameTrace D p) 0 := by
  obtain ⟨A,B,C,hA,hB,hC⟩ := singleTraces_bounded flow hN clock p
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let q := varianceMap D p
  let W := fun w => parisiPhysicalRestartEndpoint β μ (0 : Level) q q.property.1 (0,w)
  have hm : Measurable W := (measurable_parisiPhysicalRestartEndpoint β
    (Real.sqrt_pos.2 clock.1.2.2.1).ne' μ (0 : Level) q q.property.1).comp
      (measurable_const.prodMk measurable_id)
  have hi (F : ℝ →ᵇ ℝ) : Integrable (fun w => F (W w)) Paper.canonicalWienerMeasure :=
    (integrable_const ‖F‖).mono' (F.continuous.measurable.comp hm).aestronglyMeasurable
      (.of_forall fun w => F.norm_coe_le_norm (W w))
  have htrace : twoChildTrace D p = fun x => -2*A x + B x + C x := by
    rw [← hA,← hB,← hC]
    exact funext (singleTraces_pointwise D p)
  have hlevels (F : ℝ → ℝ) : scalarColumnTransition D 0 (varianceMap D p) F 0 =
      ∫ w, F (W w) ∂Paper.canonicalWienerMeasure := by
    change scalarColumnTransition D ((0 : Level) : ℝ) q F 0 = _
    rw [scalarTransition_at_levels D (0 : Level) q q.property.1]
    rfl
  simp only [htrace,hA,hB,hC,hlevels]
  change (∫ w, -2*A (W w) + B (W w) + C (W w) ∂Paper.canonicalWienerMeasure) = _
  have hAB : (∫ w, -2 * A (W w) + B (W w) ∂Paper.canonicalWienerMeasure) =
      (∫ w, -2 * A (W w) ∂Paper.canonicalWienerMeasure) +
        ∫ w, B (W w) ∂Paper.canonicalWienerMeasure := by
    simpa only [Pi.add_apply] using integral_add ((hi A).const_mul (-2)) (hi B)
  calc
    _ = (∫ w, -2 * A (W w) + B (W w) ∂Paper.canonicalWienerMeasure) +
        ∫ w, C (W w) ∂Paper.canonicalWienerMeasure := by
      simpa only [Pi.add_apply] using integral_add (((hi A).const_mul (-2)).add (hi B)) (hi C)
    _ = _ := by rw [hAB,integral_const_mul]

theorem singleForkGrouping_of_currentRows
    (flow : PhysicalColumnScalarFlowProductStatement) (variance : VarianceMapTransportStatement)
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (singletons : TaggedDisconnectedV3.SingletonMomentsV3Statement) (mass : TaggedRestrictedMassStatement)
    (oldFresh : SingleTaggedOldFreshRowsV1Statement) (sep : SingleTaggedSeparateRowsV1Statement)
    (same : SingleTaggedSameRowsV1Statement) : SingleForkGroupingV3Statement := by
  intro D K tag htag dom p hp A
  have clock := taggedClock variance htag dom
  have atom := (source.2.2.2 D K tag ⟨dom.1,dom.2.1,dom⟩ htag).1
  rw [TaggedEarlierV3.restrictedMoment_firstTag A.val 0 1 p p atom,
    transition_singleTraces flow dom.2.1 clock p]
  change TaggedEarlierV3.oldAndCurrentIntegral (D := D) A.val.base (taggedSingleFirstRead A) = _
  have hz : (∑ i : Fin 2, ∑ j : Fin 2, if hij : i ≠ j then
      taggedSingleFirstRead A (.oldPair i j hij) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [dite_eq_left hij]
      exact taggedSingleFirstOld_zero singletons mass htag dom hp A i j hij
    · exact dite_eq_right hij
  unfold TaggedEarlierV3.oldAndCurrentIntegral
  dsimp only
  rw [hz,oldFresh D K tag htag dom p hp A,sep D K tag htag dom p hp A,same D K tag htag dom p hp A]
  ring

end SKUpper.Route
