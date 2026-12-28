module
public import SKUpper.Route.TaggedSingleChildSameSeparateIntegral
import all SKUpper.Route.TaggedSingleChildGrouping
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical BoundedContinuousFunction

namespace SKUpper.Route
open private taggedClock scalarTransition_at_levels from SKUpper.Assemblies.III.TaggedLaterV3
open private sectionFive_positive_time from SKUpper.Assemblies.III.TaggedDisconnectedV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

private theorem complementaryScalar_sum {D : Trial} (p : Level)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) :
    let a := varianceMap D p
    let m := scalarColumnGradient D a
    let S := singleSameStrictTail D p
    (-2 : ℝ) * scalarColumnTransition D 0 a (fun x => 12 * cdf D p * m x ^ 4 + 12 * m x ^ 2 * S x) 0 +
      scalarColumnTransition D 0 a (fun x => 12 * m x ^ 2 * (S x)^2 + 24 * cdf D p * m x ^ 4 * S x) 0 =
      scalarColumnTransition D 0 a (fun x => 12 * deriv m x ^ 2 * m x ^ 2) 0 -
      12 * cdf D p ^ 2 * scalarColumnTransition D 0 a (fun x => m x ^ 6) 0 -
      12 * scalarColumnTransition D 0 a (fun x => m x ^ 2) 0 := by
  intro a m S
  let X := fun w => parisiPhysicalRestartEndpoint (Real.sqrt (scalarSpeed D)) (imageProfile D)
    (0 : Level) a a.property.1 (0,w)
  have hX : Measurable X :=
    (measurable_parisiPhysicalRestartEndpoint _ (Real.sqrt_pos.2 clock.1.2.2.1).ne' _
      (0 : Level) a a.property.1).comp (measurable_const.prodMk measurable_id)
  have T (F : ℝ → ℝ) : scalarColumnTransition D 0 a F 0 =
      ∫ w, F (X w) ∂Paper.canonicalWienerMeasure := by
    change scalarColumnTransition D ((0 : Level) : ℝ) a F 0 = _
    rw [scalarTransition_at_levels D (0 : Level) a a.property.1]
    rfl
  let u := jetBCF D p 0
  let v := jetBCF D p 1
  let c : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ (cdf D p)
  let s : ℝ →ᵇ ℝ := 1 - (v + c*u^2)
  have hu (x : ℝ) : u x = m x := by
    change FRSB.parisiSpatialJet _ _ (0+1) _ x = _
    rw [Nat.zero_add,FRSB.parisiSpatialJet_one]
    rfl
  have hv (x : ℝ) : v x = deriv m x := by
    have eq := FRSB.hasDerivAt_parisiSpatialJet_succ (Real.sqrt (scalarSpeed D)) (imageProfile D) 0 a x
    rw [← funext hu]
    exact eq.deriv.symm
  have hs (x : ℝ) : s x = S x := by
    simp [s,c,hu,hv,S,singleSameStrictTail,a,m]
  have integrable (F : ℝ →ᵇ ℝ) : Integrable (fun w => F (X w)) Paper.canonicalWienerMeasure :=
    (integrable_const ‖F‖).mono' (F.continuous.measurable.comp hX).aestronglyMeasurable
      (.of_forall fun w => F.norm_coe_le_norm (X w))
  have hOf : Integrable (fun w => 12 * cdf D p * m (X w) ^ 4 + 12 * m (X w) ^ 2 * S (X w))
      Paper.canonicalWienerMeasure := by
    refine (integrable (12*c*u^4 + 12*u^2*s)).congr (.of_forall fun w => ?_)
    change 12 * cdf D p * (u (X w)) ^ 4 + 12 * (u (X w)) ^ 2 * s (X w) = _
    rw [hu,hs]
  have hSep : Integrable (fun w => 12 * m (X w) ^ 2 * (S (X w)) ^ 2 +
      24 * cdf D p * m (X w) ^ 4 * S (X w)) Paper.canonicalWienerMeasure := by
    refine (integrable (12*u^2*s^2 + 24*c*u^4*s)).congr (.of_forall fun w => ?_)
    change 12 * (u (X w)) ^ 2 * (s (X w)) ^ 2 + 24 * cdf D p * (u (X w)) ^ 4 * s (X w) = _
    rw [hu,hs]
  have hFirst : Integrable (fun w => 12 * deriv m (X w) ^ 2 * m (X w) ^ 2)
      Paper.canonicalWienerMeasure := by
    refine (integrable (12*v^2*u^2)).congr (.of_forall fun w => ?_)
    change 12 * (v (X w)) ^ 2 * (u (X w)) ^ 2 = _
    rw [hv,hu]
  have hSecond : Integrable (fun w => m (X w) ^ 6) Paper.canonicalWienerMeasure := by
    exact (integrable (u^6)).congr (.of_forall fun w => congrArg (· ^ (6 : ℕ)) (hu (X w)))
  have hThird : Integrable (fun w => m (X w) ^ 2) Paper.canonicalWienerMeasure := by
    exact (integrable (u^2)).congr (.of_forall fun w => congrArg (· ^ (2 : ℕ)) (hu (X w)))
  simp_rw [T]
  rw [← integral_const_mul,← integral_add (hOf.const_mul (-2)) hSep]
  rw [← integral_const_mul,← integral_const_mul]
  have sub₁ : (∫ w, 12 * deriv m (X w) ^ 2 * m (X w) ^ 2 -
      12 * cdf D p ^ 2 * m (X w) ^ 6 ∂Paper.canonicalWienerMeasure) =
      (∫ w, 12 * deriv m (X w) ^ 2 * m (X w) ^ 2 ∂Paper.canonicalWienerMeasure) -
        (∫ w, 12 * cdf D p ^ 2 * m (X w) ^ 6 ∂Paper.canonicalWienerMeasure) :=
    integral_sub hFirst (hSecond.const_mul (12 * cdf D p ^ 2))
  have sub₂ : (∫ w, (12 * deriv m (X w) ^ 2 * m (X w) ^ 2 -
      12 * cdf D p ^ 2 * m (X w) ^ 6) - 12 * m (X w) ^ 2 ∂Paper.canonicalWienerMeasure) =
      (∫ w, 12 * deriv m (X w) ^ 2 * m (X w) ^ 2 -
        12 * cdf D p ^ 2 * m (X w) ^ 6 ∂Paper.canonicalWienerMeasure) -
        (∫ w, 12 * m (X w) ^ 2 ∂Paper.canonicalWienerMeasure) :=
    integral_sub (hFirst.sub (hSecond.const_mul (12 * cdf D p ^ 2))) (hThird.const_mul 12)
  refine Eq.trans ?_ (sub₂.trans (congrArg (· - _) sub₁))
  apply integral_congr_ae
  exact .of_forall fun w => by dsimp [S,singleSameStrictTail,a,m]; ring

theorem singleTaggedSameFreshOffBothCut_of_native
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (flow : PhysicalColumnScalarFlowProductStatement) (variance : VarianceMapTransportStatement) :
    SingleTaggedSameFreshOffBothCutV1Statement := by
  intro D K tag htag dom p hp A
  have clock := taggedClock variance htag dom
  have hρ := sectionFive_positive_time dom
  have atom := (source.2.2.2 D K tag ⟨dom.1,dom.2.1,dom⟩ htag).1 p
  have hO := singleSameSecondOldFresh_eq_transition_sum A hp.2 hρ clock flow dom.2.1 atom
  have hS := singleSameSecondSeparateOffCut_eq_transition_sum A hp.2 hρ clock flow dom.2.1 atom
  dsimp only at hO hS ⊢
  have h := complementaryScalar_sum p clock
  dsimp only at h
  linarith only [hO,hS,h]

theorem singleTaggedSameRows_of_bothCut
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (flow : PhysicalColumnScalarFlowProductStatement) (variance : VarianceMapTransportStatement)
    (both : SingleTaggedSameSecondBothCutV1Statement) : SingleTaggedSameRowsV1Statement :=
  singleTaggedSameRows_of_updated source
    (singleTaggedSameUpdated_of_otherRows flow variance source
      (singleTaggedSameOtherUpdated_of_freshRows flow variance
        (singleTaggedSameFreshUpdated_of_cutRows both
          (singleTaggedSameFreshOffBothCut_of_native source flow variance))))

end SKUpper.Route
