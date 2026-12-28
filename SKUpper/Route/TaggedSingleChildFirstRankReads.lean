module
public import SKUpper.Route.TaggedSingleChildFirstRankLaw
public import SKUpper.Route.TaggedSingleChildFirstSeparateScoreTerms
public import SKUpper.Route.TaggedSingleChildSameOldFreshIntegral
public import SKUpper.Route.TaggedTiedFourFirstRankJet
import all SKUpper.Route.TaggedTiedFourFirstRankJet
import QuantitativeFollowup.ScalarFutureContinuity

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKUpper.Route
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem singleSameStrictTail_pairJet {D : Trial} (p : Level)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) (x : ℝ) :
    let a := varianceMap D p
    (∫ r in Ioi p, tiedFourPairContinuation D a (varianceMap D r) x ∂freeMeasure D)
        = singleSameStrictTail D p x ∧
    (∫ r in Ioi p, deriv (tiedFourPairContinuation D a (varianceMap D r)) x ∂freeMeasure D)
        = deriv (singleSameStrictTail D p) x := by
  intro a
  have F (x : ℝ) : (∫ r in Ioi p, tiedFourPairContinuation D a (varianceMap D r) x ∂freeMeasure D) =
      singleSameStrictTail D p x := by
    have h := taggedStrictPairTail_eq D clock flow hN 0 p (fun _ => x)
    refine Eq.trans ?_ h
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    exact (taggedScalarPairFrom_eq_columnTransition D clock flow hN 0 a (varianceMap D r)
      (clock.1.2.2.2.2.1.monotone (show p < r from hr).le) (fun _ => x)).symm
  have hd := tiedFour_diff_freeTail clock.1 p x
  have eq : (fun y => ∫ r in Ioi p, tiedFourPairContinuation D a (varianceMap D r) y ∂freeMeasure D) =
      singleSameStrictTail D p := funext F
  change HasDerivAt (fun y => ∫ r in Ioi p, tiedFourPairContinuation D a (varianceMap D r) y ∂freeMeasure D)
    (∫ r in Ioi p, deriv (tiedFourPairContinuation D a (varianceMap D r)) x ∂freeMeasure D) x at hd
  rw [eq] at hd
  exact ⟨F x,hd.deriv.symm⟩

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 350000 in
theorem singleForkFirstPairReads_joint {D : Trial}
    (clock : VarianceClockGeometry D) (p : Level) :
    Measurable (fun z : Level × ℝ => singleForkFirstPairRead D p z.1 z.2) ∧
      Measurable (fun z : Level × ℝ => singleForkFirstPairSlope D p z.1 z.2) := by
  let β := Real.sqrt (scalarSpeed D)
  let a := varianceMap D p
  let param : Level × ℝ → ScalarFutureParameters := fun z => (imageProfile D,a,z.1,z.2)
  have hParam : Continuous param :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  let retime : Level × ℝ → Level × ℝ := fun z => (varianceMap D z.1,z.2)
  have hi : Measurable retime :=
    ((clock.2.2.2.2.1.monotone.measurable).comp measurable_fst).prodMk measurable_snd
  let read : ScalarFutureParameters → ℝ := fun z => scalarFutureSquareExtended β z.1 z.2.1 z.2.2.1 z.2.2.2
  let slope : ScalarFutureParameters → ℝ := fun z => scalarFutureSquareDerivativeExtended β z.1 z.2.1 z.2.2.1 z.2.2.2
  have hr : Continuous read := continuous_scalarFutureSquareExtended β
  have hs : Continuous slope :=
    continuous_scalarFutureSquareDerivativeExtended β (Real.sqrt_pos.2 clock.2.2.1).ne'
  change Measurable ((read ∘ param) ∘ retime) ∧ Measurable ((slope ∘ param) ∘ retime)
  exact ⟨(hr.comp hParam).measurable.comp hi,(hs.comp hParam).measurable.comp hi⟩

theorem singleForkFirstPairSlope_eq {D : Trial} (clock : VarianceClockGeometry D)
    (p r : Level) (h : p ≤ r) (x : ℝ) :
    singleForkFirstPairSlope D p r x =
      deriv (tiedFourPairContinuation D (varianceMap D p) (varianceMap D r)) x := by
  let β := Real.sqrt (scalarSpeed D)
  let a := varianceMap D p
  let b := varianceMap D r
  have ord : a ≤ b := clock.2.2.2.2.1.monotone h
  have e : scalarFutureSquare β (imageProfile D) a b ord = tiedFourPairContinuation D a b := by
    funext y
    exact ((scalarFutureSquareExtended_eq β (imageProfile D) a b ord y).symm.trans
      (orderedSquare_eq_pair D a b ord y))
  have hd := hasDerivAt_scalarFutureSquare β (Real.sqrt_pos.2 clock.2.2.1).ne' (imageProfile D) a b ord x
  rw [e] at hd
  exact (scalarFutureSquareDerivativeExtended_eq β (imageProfile D) a b ord x).trans hd.deriv.symm

theorem singleForkOriginalArm_pairJet {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (i : Fin 2)
    (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ (1 : Level))
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) (x : ℝ) :
    let T := A.val.base.skeleton
    let t := T.terminal i
    let ν := addressRankMeasure D T
    (∫ b, if (choiceAddress D T b).1 = t then singleForkFirstPairRead D p (choiceAddress D T b).2 x
        else 0 ∂ν) = singleSameStrictTail D p x ∧
    (∫ b, if (choiceAddress D T b).1 = t then singleForkFirstPairSlope D p (choiceAddress D T b).2 x
        else 0 ∂ν) = deriv (singleSameStrictTail D p) x := by
  intro T t ν
  let a := varianceMap D p
  let q := varianceMap D
  obtain ⟨hf,hg⟩ := singleForkFirstPairReads_joint clock.1 p
  let input : Level → Level × ℝ := fun r => (r,x)
  have hi : Measurable input := measurable_id.prodMk measurable_const
  have hRead : Measurable (fun r : Level => singleForkFirstPairRead D p r x) :=
    by
      change Measurable ((fun z : Level × ℝ => singleForkFirstPairRead D p z.1 z.2) ∘ input)
      exact hf.comp hi
  have hSlope : Measurable (fun r : Level => singleForkFirstPairSlope D p r x) :=
    by
      change Measurable ((fun z : Level × ℝ => singleForkFirstPairSlope D p z.1 z.2) ∘ input)
      exact hg.comp hi
  obtain ⟨intRead,intSlope⟩ := singleSameStrictTail_pairJet p clock flow hN x
  have sameRead : (∫ r in Ioi p, singleForkFirstPairRead D p r x ∂freeMeasure D) =
      (∫ r in Ioi p, tiedFourPairContinuation D a (q r) x ∂freeMeasure D) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    exact orderedSquare_eq_pair D a (q r) (clock.1.2.2.2.2.1.monotone (show p < r from hr).le) x
  have sameSlope : (∫ r in Ioi p, singleForkFirstPairSlope D p r x ∂freeMeasure D) =
      (∫ r in Ioi p, deriv (tiedFourPairContinuation D a (q r)) x ∂freeMeasure D) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    exact singleForkFirstPairSlope_eq clock.1 p r (show p < r from hr).le x
  exact ⟨(singleForkOriginalArm_integral A hp i hatom _ hRead).trans (sameRead.trans intRead),
    (singleForkOriginalArm_integral A hp i hatom _ hSlope).trans (sameSlope.trans intSlope)⟩

end SKUpper.Route
