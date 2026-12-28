module
public import SKUpper.Route.Marked.RoundedClockNativeFive
public import SKUpper.MarkedAdapters.IncidentRootPhysicalPairV4
public import SKUpper.MarkedAdapters.CompensatingClockPotentialV4
import all SKUpper.MarkedAdapters.CompensatingClockPotentialV4

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.Marked.IncidentSpatial

namespace SKUpper.Route.MarkedHeat

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private theorem clockRootFuture_integrable (D E : Trial) (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) (color : Fin 2) :
    Integrable (fun z : Couplings ((D.N-1)+2) × Level =>
      extendedMean D z.2 * sourceFutureSquare R z.1 0 z.2 0 (sourceProbeFeature D color))
      ((rowRoot R).prod (freeMeasure E)) := by
  let _ := rowRoot_probability R (rootTilt _ R hR)
  let _ : IsFiniteMeasure (freeMeasure E) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  let F := sourceProbeFeature D color
  have hF (σ : SourceSpin D) : ‖F σ‖ ≤ 1 := by
    simp [F,sourceProbeFeature,Real.norm_eq_abs]
  have hm := (measurable_rootFutureSquareV4 R hR 0 F).comp measurable_swap
  refine Integrable.of_bound (((measurable_extendedMean D).comp measurable_snd).mul hm).aestronglyMeasurable 1
    (.of_forall fun z => ?_)
  rw [norm_mul]
  have h := norm_rootFutureSquare_leV4 R hR z.1 z.2 0 F 1 zero_le_one hF
  rw [one_mul] at h
  have he : ‖extendedMean D z.2‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (extendedMean_mem_unit D z.2).1]
    exact (extendedMean_mem_unit D z.2).2
  exact (mul_le_mul he h (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem clockRootFuture_strict (D E : Trial) (R : CascadeRow ((D.N-1)+2)) (color : Fin 2)
    (g : Couplings ((D.N-1)+2)) :
    (∫ r in Ioi (0:Level), extendedMean D r * sourceFutureSquare R g 0 r 0 (sourceProbeFeature D color)
      ∂freeMeasure E) =
    ∫ r, extendedMean D r * sourceFutureSquare R g 0 r 0 (sourceProbeFeature D color) ∂freeMeasure E := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun r => by
    by_cases h : (0:Level) < r
    · simp [h]
    · have h0 : r = 0 := le_antisymm (le_of_not_gt h) r.property.1
      simp [h0,extendedMean_zero]

theorem roundedClockIndependentPair_eq_rootFuture (D : Trial) {k : ℕ} (H : HistoryTree k)
    (j : ℕ) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (color : Fin 2) :
    let E := roundedTrialV5 D (sourceMesh H.original) j
    roundedClockIndependentPair D H j R color =
      ∫ g, (∫ r in Ioi (0:Level), extendedMean D r *
        sourceFutureSquare R g 0 r 0 (sourceProbeFeature D color) ∂freeMeasure E) ∂rowRoot R := by
  intro E
  let _ := rowRoot_probability R (rootTilt _ R hR)
  let _ : IsFiniteMeasure (freeMeasure E) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  let F := sourceProbeFeature D color
  let Q := fun (g : Couplings ((D.N-1)+2)) r => extendedMean D r * sourceFutureSquare R g 0 r 0 F
  let V := fun r => extendedMean D r * rowTestValue D R (independentPairTreeV4 r) (fun σ => F (σ 0) * F (σ 1))
  have hQ r : (∫ g, Q g r ∂rowRoot R) = V r := by
    dsimp only [Q,V]
    rw [integral_const_mul,rootFutureSquare_oldIntegralV4 D R hR]
  have hV : Measurable V := by
    rw [← funext hQ]
    exact (((measurable_extendedMean D).comp measurable_fst).mul
      (measurable_rootFutureSquareV4 R hR 0 F)).stronglyMeasurable.integral_prod_right'.measurable
  have rankMap : (freeRanks D.s).map (freeQuantile E) = freeMeasure E :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map E.profile.val E.s
  calc
    _ = ∫ r, V r ∂freeMeasure E := by
      change (∫ w, V (freeQuantile E w) ∂freeRanks D.s) = _
      rw [← rankMap]
      exact (integral_map (QuantitativeFollowup.parisiFreeQuantile_measurable E.profile.val E.s).aemeasurable
        hV.aestronglyMeasurable).symm
    _ = ∫ r, ∫ g, Q g r ∂rowRoot R ∂freeMeasure E := integral_congr_ae (.of_forall fun r => (hQ r).symm)
    _ = ∫ g, (∫ r, Q g r ∂freeMeasure E) ∂rowRoot R :=
      (integral_integral_swap (clockRootFuture_integrable D E R hR color)).symm
    _ = _ := integral_congr_ae (.of_forall fun g => (clockRootFuture_strict D E R color g).symm)

theorem roundedClockEntryScore_rootAverage (D : Trial) {k : ℕ} (H : HistoryTree k) (j : ℕ)
    (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (color : Fin 2)
    (hμ : R.μ = (roundedTrialV5 D (sourceMesh H.original) j).profile.val) (hs : R.s = D.s) :
    (∫ g, compensatingClockEntryScore D R color g 0 0 ∂rowRoot R) =
      -(incidentVariance D / 2) * (1 - roundedClockIndependentPair D H j R color) := by
  let E := roundedTrialV5 D (sourceMesh H.original) j
  let _ := rowRoot_probability R (rootTilt _ R hR)
  let _ : IsFiniteMeasure (freeMeasure E) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have free : QuantitativeFollowup.parisiFreeMeasure R.μ R.s = freeMeasure E :=
    congrArg₂ QuantitativeFollowup.parisiFreeMeasure hμ hs
  have hJ := (clockRootFuture_integrable D E R hR color).integral_prod_left
  have hPair := roundedClockIndependentPair_eq_rootFuture D H j R hR color
  change roundedClockIndependentPair D H j R color =
    ∫ g, (∫ r in Ioi (0:Level), extendedMean D r *
      sourceFutureSquare R g 0 r 0 (sourceProbeFeature D color) ∂freeMeasure E) ∂rowRoot R at hPair
  simp_rw [clockRootFuture_strict D E R color] at hPair
  simp only [compensatingClockEntryScore,extendedMean_zero,zero_mul,sub_zero,neg_div,free]
  simp_rw [clockRootFuture_strict D E R color]
  rw [integral_const_mul,integral_sub (integrable_const _) hJ,integral_const,probReal_univ,one_smul,← hPair]

end SKUpper.Route.MarkedHeat
