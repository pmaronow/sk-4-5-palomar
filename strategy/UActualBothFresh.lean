module
public import UPhysicalMomentCS
public import UActualBinding
public import SKUpper.Assemblies.III.RouteSingleForkNativeAmplitude
import all SKUpper.Assemblies.III.RouteSingleForkNativeFlatRows
import all SKUpper.Assemblies.III.RouteSingleForkOccupiedCount
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import all SKUpper.Route.BothFreshReusedPair
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory SKUpper SKUpper.Route FourPapersCommon QuantitativePaper
open scoped Classical BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false

namespace SKSharp
noncomputable section

open Marked.NativeSchedule
open private reservedMoveWeightBound from SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
open private scalarCumulant_abs_leV4 from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
open private replicaSquare_le from SKUpper.Route.BothFreshReusedPair
open private nativeRowIndex from SKUpper.Assemblies.III.RouteSingleForkOccupiedCount
open private singleForkScheduledFlatPayoff_zero from SKUpper.Assemblies.III.RouteSingleForkNativeFlatRows

theorem actualBothFreshRowBound {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {choices : SourceChoices D} (g : Marked.NativeSchedule.AllGeometry choices)
    (J : RowIndex choices singleForkFamily)
    {first second : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)}
    (origins : singleForkNativeRankOrigins g J first second)
    (q : Level) (w : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ) :
    |singleForkScheduledFlatPayoff g J q w| ≤
      (384 * |sourcePrefactor D false|) * singleForkNamedRankPrice D first second w := by
  have hnonneg := singleForkNamedRankPrice_nonneg D first second w
  by_cases h : singleForkScheduledFlatPayoff g J q w = 0
  · rw [h,abs_zero]
    positivity
  have hq : q ∈ physicalInterior := by
    by_contra nq
    exact h (by simp [singleForkScheduledFlatPayoff,nq])
  let Q : SingleForkExterior := ⟨q,hq⟩
  let z := shapePoint Q J.shapeKey.1 J.shapeKey.2 w
  let A := (singleForkScheduledChoice choices g Q).val
  let row := J.row g
  let u := row.firstMove Q z.1.2
  let v := row.secondMove Q z.1.2 z.2
  let U := u.apply A.first
  let V := v.apply (A.second u)
  let X := A.summand u v
  have hvalue : singleForkScheduledFlatPayoff g J q w = sourcePrefactor D false *
      J.payoff g (singleForkScheduledBothFreshReadout choices g) z := by
    simp only [singleForkScheduledFlatPayoff,dite_eq_left hq]
    rfl
  have hz : z ∈ J.occupied := by
    by_contra hn
    apply h
    have hoff : z ∉ row.occupied := hn
    rw [hvalue,Marked.NativeSchedule.RowIndex.payoff,indicator_of_notMem hoff,mul_zero]
  obtain ⟨hf,hs⟩ := origins Q w h
  have hf' : X.history.testedOrigin X.first = .drawn (singleForkRowRankName J first) (w first) := hf
  have hs' : X.history.testedOrigin X.second = .drawn (singleForkRowRankName J second) (w second) := hs
  obtain ⟨i,hi,_,hmi⟩ := singleForkScheduledOriginAtRank J g Q w hz X.first hf'
  obtain ⟨j,hj,_,hmj⟩ := singleForkScheduledOriginAtRank J g Q w hz X.second hs'
  have hi' := singleForkRowRankName_injective J hi
  have hj' := singleForkRowRankName_injective J hj
  have hdrawn : singleForkDrawnV4 X = true := by simp [singleForkDrawnV4,hf',hs',isDrawn]
  have hphys := physicalSourceMoment_abs_le D hN clock.1.1 clock X 0 1
    (fun h => U.distinct (V.keep.spin_injective h)) V.distinct
  have hphys' : |physicalSourceMoment D X 0 1 (fun _ => 1)| ≤
      singleForkNamedRankPrice D first second w := by
    rw [hi'] at hmi
    rw [hj'] at hmj
    have e₁ : pairMeet X.history.original X.first = freeQuantile D (w first) := hmi
    have e₂ : pairMeet X.history.original X.second = freeQuantile D (w second) := hmj
    have ss (q : Level) : varianceIntegrand D q + physicalThermalSquare D q ≤ singleForkReplicaDefectV4 D q := by
      rw [← replica_centered_square D clock.1.1 q]
      have hh := replicaSquare_le D clock.1.1 q
      unfold RouteSingleForkPhysicalState.replicaDefectSquare at hh
      rwa [integral_map measurable_snd.aemeasurable (measurable_of_finite _).aestronglyMeasurable] at hh
    unfold singleForkNamedRankPrice
    have hPow := mul_le_mul (Real.sqrt_le_sqrt (ss (pairMeet X.history.original X.first)))
      (Real.sqrt_le_sqrt (ss (pairMeet X.history.original X.second)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact hphys.trans (by simpa only [e₁,e₂] using hPow)
  have hu : |u.coefficient D A.base.skeleton| ≤ 4 := by
    have hbound := reservedMoveWeightBound D A.base.skeleton u (L := 2) (by norm_num) (by norm_num)
    norm_num at hbound
    exact hbound
  have hArity : (U.arity : ℝ) ≤ 4 := by
    exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
  have hv : |v.coefficient D U.after.skeleton| ≤ 16 := by
    have hbound := reservedMoveWeightBound D U.after.skeleton v (L := 4) (by norm_num) hArity
    norm_num at hbound
    exact hbound
  have hcoef : |row.coefficient z| ≤ 64 := by
    change |u.coefficient D A.base.skeleton * v.coefficient D U.after.skeleton| ≤ 64
    rw [abs_mul]
    exact (mul_le_mul hu hv (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hscalar := scalarCumulant_abs_leV4 D Marked.normalizedRowLawsV3.1 clock mass X 0 1
  have hon : z ∈ row.occupied := hz
  rw [hvalue,Marked.NativeSchedule.RowIndex.payoff,indicator_of_mem hon]
  change |sourcePrefactor D false *
    (row.coefficient z * (if singleForkDrawnV4 X then singleForkRawTestV4 (D := D) X else 0))| ≤ _
  rw [ite_eq_left hdrawn,singleForkRawTestV4]
  simp only [abs_mul]
  have hrest := mul_le_mul hscalar hphys' (abs_nonneg _) (by norm_num)
  have hweighted := mul_le_mul hcoef hrest (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  calc
    _ ≤ |sourcePrefactor D false| * (64 * (6 * singleForkNamedRankPrice D first second w)) :=
      mul_le_mul_of_nonneg_left hweighted (abs_nonneg _)
    _ = _ := by ring

private theorem actualBothFreshRowIntegral {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {choices : SourceChoices D} (g : Marked.NativeSchedule.AllGeometry choices)
    (J : RowIndex choices singleForkFamily) (q : Level) :
    |∫ w, singleForkScheduledFlatPayoff g J q w
      ∂reservedRankLawV4 D (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)| ≤
      (384*|sourcePrefactor D false|)*defect D := by
  let C := 384*|sourcePrefactor D false|
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (abs_nonneg _)
  have hD := vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
    (oldTime D) (oldTimeBound D)
  rcases singleForkNativeFixedRankNames g J with h | ⟨first,second,h⟩
  · simp only [h,integral_zero,abs_zero]
    exact mul_nonneg hC hD
  · let price := singleForkNamedRankPrice D first second
    let ν := reservedRankLawV4 D (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)
    let f := singleForkScheduledFlatPayoff g J q
    obtain ⟨hi,hval⟩ := singleForkNamedRankPrice_integral D clock.1.1 first second univ
    rw [Measure.restrict_univ] at hi hval
    have hm : AEStronglyMeasurable f ν :=
      ((measurable_singleForkScheduledFlatPayoff g J clock mass).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hPrice := fun w => actualBothFreshRowBound hN clock mass g J h q w
    have hfi : Integrable f ν := (hi.const_mul C).mono' hm (.of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact hPrice w)
    have hval' : (∫ w, price w ∂ν) ≤ defect D := hval.trans (by
      split
      · rfl
      · exact singleForkDistinctRankMass_le_defect D clock.1.1)
    calc
      _ ≤ ∫ w, |f w| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ w, C * price w ∂ν := integral_mono hfi.abs (hi.const_mul C) hPrice
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hval' hC

theorem actualBothFreshAmplitude {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (B : SingleForkRestoredBindingV4 D) :
    AEStronglyMeasurable B.source.bothFresh ((freeMeasure D).restrict physicalInterior) ∧
    ∀ q ∈ physicalInterior, |B.source.bothFresh q| ≤
      (singleForkOccupiedRowBound:ℝ) * (384*|sourcePrefactor D false|) * defect D := by
  let select := fun k (H : HistoryTree k) => realizeTrialRows D clock.1.1 H
  let choices : SourceChoices D := fun k H => (select k H).choose
  let g : Marked.NativeSchedule.AllGeometry choices := fun k H => (select k H).choose_spec.1
  let _ := Fintype.ofFinite (RowIndex choices singleForkFamily)
  let _ := Marked.freeRanks_finite D
  let pruning := Marked.compensatedSourcePrunedRecordV3
  let I := RowIndex choices singleForkFamily
  let F (J : I) (q : Level) := ∫ w, singleForkScheduledFlatPayoff g J q w
    ∂reservedRankLawV4 D (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)
  have hAll (q : Level) (hq : q ∈ physicalInterior) :
      B.source.bothFresh q = ∑ J : I, F J q :=
    singleForkSelectedBothFresh_eq_flatRows g clock mass pruning B q hq
  have hm (J : I) : Measurable (F J) := by
    apply StronglyMeasurable.measurable
    exact (measurable_singleForkScheduledFlatPayoff g J clock mass).stronglyMeasurable.integral_prod_right'
  have hInt : MeasurableSet physicalInterior :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  refine ⟨(Finset.measurable_sum (Finset.univ : Finset I)
    (f := F) (fun J _ => hm J)).aestronglyMeasurable.congr ?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ := freeMeasure D) hInt] with q hq
    exact (hAll q hq).symm
  · intro q hq
    rw [hAll q hq]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    let e := nativeRowIndex choices g
    rw [← e.sum_comp (fun J => |F J q|)]
    have hD := vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
      (oldTime D) (oldTimeBound D)
    have hC : 0 ≤ 384*|sourcePrefactor D false| := by positivity
    have hh := singleForkScheduled_sum_le_of_occupied choices g (fun i => |F (e i) q|)
      (cap := (384*|sourcePrefactor D false|)*defect D) (mul_nonneg hC hD)
      (fun i hi => by
        have he : ¬ (e i).occupied.Nonempty :=
          fun hn => hi ((mem_singleForkOccupiedRows choices g i).2 hn)
        simp only [F,singleForkScheduledFlatPayoff_zero g (e i) he,integral_zero,abs_zero])
      (fun i _ => actualBothFreshRowIntegral hN clock mass g (e i) q)
    exact hh.trans_eq (by ring)

end
end SKSharp
