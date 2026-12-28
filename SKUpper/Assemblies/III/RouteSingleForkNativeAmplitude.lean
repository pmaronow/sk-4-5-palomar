module
public import SKUpper.Assemblies.III.RouteSingleForkFixedNames
public import SKUpper.Assemblies.III.RouteSingleForkPhysicalAmplitude
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

open Marked.NativeSchedule
open private reservedMoveWeightBound from SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
open private scalarCumulant_abs_leV4 from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4

theorem singleForkNativeAmplitude
    (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {choices : SourceChoices D} (g : AllGeometry choices)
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
    rw [hvalue,RowIndex.payoff,indicator_of_notMem hoff,mul_zero]
  obtain ⟨hf,hs⟩ := origins Q w h
  have hf' : X.history.testedOrigin X.first = .drawn (singleForkRowRankName J first) (w first) := hf
  have hs' : X.history.testedOrigin X.second = .drawn (singleForkRowRankName J second) (w second) := hs
  obtain ⟨i,hi,_,hmi⟩ := singleForkScheduledOriginAtRank J g Q w hz X.first hf'
  obtain ⟨j,hj,_,hmj⟩ := singleForkScheduledOriginAtRank J g Q w hz X.second hs'
  have hi' := singleForkRowRankName_injective J hi
  have hj' := singleForkRowRankName_injective J hj
  have hdrawn : singleForkDrawnV4 X = true := by simp [singleForkDrawnV4,hf',hs',isDrawn]
  have hphys := physicalSourceMoment_one_abs_le_replicaDefects endpoint domain hρ X 0 1
    (fun h => U.distinct (V.keep.spin_injective h)) V.distinct
  have hphys' : |physicalSourceMoment D X 0 1 (fun _ => 1)| ≤
      singleForkNamedRankPrice D first second w := by
    rw [hi'] at hmi
    rw [hj'] at hmj
    have e₁ : pairMeet X.history.original X.first = freeQuantile D (w first) := hmi
    have e₂ : pairMeet X.history.original X.second = freeQuantile D (w second) := hmj
    unfold singleForkNamedRankPrice
    simpa only [e₁,e₂] using hphys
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
  rw [hvalue,RowIndex.payoff,indicator_of_mem hon]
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

end SKUpper.Route
