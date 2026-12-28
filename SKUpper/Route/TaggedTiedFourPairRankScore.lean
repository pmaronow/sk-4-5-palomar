module
public import SKUpper.Route.TaggedTiedFourPairScore
public import SKUpper.Assemblies.III.RouteTiedTaggedRecordScore
import all SKUpper.Assemblies.III.RouteTiedTaggedRecordScore
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Route.TaggedTiedFourPairContinuation
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKUpper.Route

open Marked TaggedLaterV3
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3
open private imageCDF_eq_left_of_pos from SKUpper.Assemblies.III.RouteTiedTaggedRecordScore

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private theorem tiedFour_pairEdge_openRead_aestronglyMeasurable (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) (hab : a ≤ b) (x : ℝ) :
    AEStronglyMeasurable (fun r : Level => scalarColumnTransition D a r (fun y =>
      scalarColumnGradient D r y * tiedFourPairContinuation D r b y) x)
      ((imageFreeMeasure D).restrict (Ioo a b)) := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D clock
  let μ := freshEdge R 0 a b (fun _ => x)
  let _ : IsProbabilityMeasure μ := edgeProb R hR 0 a b (fun _ => x) hab
  let field (z : Level × VectorBrownianSample 1) := edgeField R a (fun _ => x) z.2 z.1 0
  let U (z : Level × VectorBrownianSample 1) := scalarColumnGradient D z.1 (field z)
  let V (z : Level × VectorBrownianSample 1) := scalarColumnGradient D b (field (b,z.2))^2
  have hclock (i : Fin 1) : Measurable (R.clock i) := ((hR.2.2.2 i).2.1).measurable
  have args : Measurable (fun z : Level × VectorBrownianSample 1 =>
      (a,(fun _ : Fin 1 => x),z.2,z.1)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  have hf : Measurable field :=
    (measurable_pi_apply 0).comp ((measurable_edgeField R hclock).comp args)
  have hu : Measurable U := (Paper.continuous_parisiGradient _ _).measurable.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk hf)
  have hv : Measurable V := ((tied_gradient_measurable D b).comp
    (hf.comp (measurable_const.prodMk measurable_snd))).pow_const 2
  apply ((hu.mul hv).stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable.congr
  exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
    tiedFour_pairEdge_tower D clock a r b hr.1.le hr.2.le x

theorem tiedFourPairContinuation_deriv_eq_rankRows {D : Trial}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    {s t : Level} (hst : s < t) (x : ℝ) :
    let a := varianceMap D s
    let b := varianceMap D t
    let q := fun w => varianceMap D (freeQuantile D w)
    let u := scalarColumnGradient D
    deriv (tiedFourPairContinuation D a b) x =
      scalarColumnTransition D a b
        (fun y => 2 * u b y * testedChildOnRanks D t y - cdf D t * u b y ^ 3) x -
      cdf D s * u a x * tiedFourPairContinuation D a b x -
      ∫ w in {w | s < freeQuantile D w ∧ freeQuantile D w < t},
        scalarColumnTransition D a (q w) (fun y =>
          u (q w) y * tiedFourPairContinuation D (q w) b y) x ∂freeRanks D.s := by
  intro a b q u
  let ϕ := fun r : Level => scalarColumnTransition D a r (fun y =>
    u r y * tiedFourPairContinuation D r b y) x
  let C := imageFreeMeasure D
  let S := {w | s < freeQuantile D w ∧ freeQuantile D w < t}
  have mono := clock.1.2.2.2.2.1
  have hab : a < b := mono hst
  have hQ : Measurable (freeQuantile D) :=
    parisiFreeQuantile_measurable D.profile.val D.s
  have hfree : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hq : Measurable q := mono.monotone.measurable.comp hQ
  have hrank : (freeRanks D.s).map q = C := by
    change _ = imageFreeMeasure D
    rw [show q = varianceMap D ∘ freeQuantile D from rfl,
      ← Measure.map_map mono.monotone.measurable hQ,
      hfree]
    rfl
  have hPre : q ⁻¹' Ioo a b = S := by
    ext w
    exact ⟨fun h => ⟨mono.lt_iff_lt.mp h.1,mono.lt_iff_lt.mp h.2⟩,
      fun h => ⟨mono h.1,mono h.2⟩⟩
  have hMap : ((freeRanks D.s).restrict S).map q = C.restrict (Ioo a b) := by
    rw [← hPre,← Measure.restrict_map hq measurableSet_Ioo,hrank]
  have hStem : (∫ r in Ioo a b, ϕ r ∂C) = ∫ w in S, ϕ (q w) ∂freeRanks D.s := by
    rw [← hMap]
    apply integral_map hq.aemeasurable
    rw [hMap]
    exact tiedFour_pairEdge_openRead_aestronglyMeasurable D clock a b hab.le x
  have hc (p : Level) : Paper.parisiCDF (imageProfile D) (varianceMap D p) = cdf D p :=
    (clock.2.1 p).1
  have left : (imageProfile D : Measure Level).real (Iio b) = cdf D t :=
    (imageCDF_eq_left_of_pos D clock.2 (a.property.1.trans_lt hab)).trans (hc t)
  have tail (y : ℝ) :
      cdf D t * u b y ^ 3 + 2 * u b y * deriv (u b) y =
        2 * u b y * testedChildOnRanks D t y - cdf D t * u b y ^ 3 := by
    have ht := testedChildRankContribution flow hN clock t y
    change testedChildOnRanks D t y = deriv (u b) y + cdf D t * u b y ^ 2 at ht
    rw [ht]
    ring
  have h := tiedFourPairContinuation_deriv_eq_openEdge D clock a b hab x
  change deriv (tiedFourPairContinuation D a b) x =
    scalarColumnTransition D a b (fun y => (imageProfile D : Measure Level).real (Iio b) *
      u b y ^ 3 + 2 * u b y * deriv (u b) y) x -
    Paper.parisiCDF (imageProfile D) a * u a x * tiedFourPairContinuation D a b x -
    ∫ r in Ioo a b, ϕ r ∂parisiFreeMeasure (imageProfile D) D.s at h
  rw [h,left,show Paper.parisiCDF (imageProfile D) a = cdf D s from hc s,
    ← clock.2.2.2.1,hStem]
  rw [show (fun y => cdf D t * u b y ^ 3 + 2 * u b y * deriv (u b) y) =
    (fun y => 2 * u b y * testedChildOnRanks D t y - cdf D t * u b y ^ 3) from funext tail]

end SKUpper.Route
