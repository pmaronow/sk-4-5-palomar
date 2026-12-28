module
public import SKUpper.Assemblies.III.RouteSingleForkNativePhysicalVariation
public import SKUpper.Assemblies.III.RouteSingleForkNativeJointVariation
import all SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
import all SKUpper.Assemblies.III.RouteSingleForkFinalReadout
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open Set
open scoped Classical ENNReal

namespace SKUpper.Route

open Marked.NativeSchedule
open private testedMeetPair testedMeetPair_of_heq from SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
open private finalFiberAt_eq_lift from SKUpper.Assemblies.III.RouteSingleForkFinalReadout

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {D : Trial} {choices : SourceChoices D}
  (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

theorem singleForkFinal_namedMeetLevels
    (i j : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount))
    (origins : singleForkNativeRankOrigins g J i j)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (a : SingleForkExterior)
    (pay : singleForkScheduledFlatPayoff g J a.val (reservedRankAppendV4 _ _ (x,y)) ≠ 0) :
    let w := shapeParams J.shapeKey.1 x
    let v := shapeParams J.shapeKey.2 y
    let t := reservedRankAppendV4 _ _ (x,y)
    let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v a)
    pairMeet X.history.original X.first = freeQuantile D (t i) ∧
      pairMeet X.history.original X.second = freeQuantile D (t j) := by
  intro w v t X
  let z := shapePoint a J.shapeKey.1 J.shapeKey.2 t
  have ez : z = ((a,w),v) := shapePoint_append _ _ _ _ _
  have occ : ((a,w),v) ∈ J.occupied := (singleForkFinal_payingMeetLevels J g x y a pay).1
  have hz : z ∈ J.occupied := ez.symm ▸ occ
  let p := J.lift ⟨z,hz⟩
  have hp := J.lift_support ⟨z,hz⟩
  let A := (singleForkScheduledChoice choices g a).val
  let r := (J.row g).firstMove a z.1.2
  let s := (J.row g).secondMove a z.1.2 z.2
  let Y := A.summand r s
  obtain ⟨h₁,h₂⟩ := origins a t pay
  obtain ⟨i',ei,_,hmi⟩ := singleForkScheduledOriginAtRank J g a t hz Y.first h₁
  obtain ⟨j',ej,_,hmj⟩ := singleForkScheduledOriginAtRank J g a t hz Y.second h₂
  have ei' : i' = i := singleForkRowRankName_injective J ei
  have ej' : j' = j := singleForkRowRankName_injective J ej
  rw [ei'] at hmi
  rw [ej'] at hmj
  have hFinal : singleForkFinalFiberAt J w v a = p :=
    (finalFiberAt_eq_lift J w v a occ).trans (congrArg J.lift (Subtype.ext ez.symm))
  have hm : testedMeetPair Y = testedMeetPair X := by
    let read (s : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
      testedMeetPair ((singleForkScheduledChoice choices g s.1.1).val.summand
        ((J.row g).firstMove s.1.1 s.1.2)
        ((J.row g).secondMove s.1.1 s.1.2 s.2))
    change read z = testedMeetPair (singleForkFinalSummand J (singleForkFinalFiberAt J w v a))
    rw [hFinal,← show J.flatten p = z from J.flatten_lift ⟨z,hz⟩]
    exact testedMeetPair_of_heq (J.row_firstAppend_flatten g p hp.1)
      (J.row_secondAppend_flatten g p hp.1 hp.2.1)
  exact ⟨(congrArg Prod.fst hm).symm.trans hmi,(congrArg Prod.snd hm).symm.trans hmj⟩

theorem singleForkNativeStrictPhysicalFactors
    (endpoint : PhysicalSourceEndpointStatement) {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    (i j : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount))
    (origins : singleForkNativeRankOrigins g J i j)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (a : SingleForkExterior)
    (pay : singleForkScheduledFlatPayoff g J a.val (reservedRankAppendV4 _ _ (x,y)) ≠ 0)
    (strict : ∀ k, a.val ≠ freeQuantile D (reservedRankAppendV4 _ _ (x,y) k)) :
    let w := shapeParams J.shapeKey.1 x
    let v := shapeParams J.shapeKey.2 y
    let S : Set Level := Subtype.val '' singleForkScheduledClockCell J w v
    let P := singleForkNamedRankPrice D i j (reservedRankAppendV4 _ _ (x,y))
    (∀ q ∈ S, |singleForkFinalPhysicalOnLevel J w v q| ≤ P) ∧
      eVariationOn (singleForkFinalPhysicalOnLevel J w v) S ≤ ENNReal.ofReal P := by
  intro w v S P
  let C := singleForkScheduledClockCell J w v
  let F := singleForkFinalPhysicalReadout J w v
  let H := singleForkFinalPhysicalOnLevel J w v
  let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v a)
  let E : SingleForkExterior → Level := Subtype.val
  let t := reservedRankAppendV4 J.shapeKey.1.rankCount J.shapeKey.2.rankCount (x,y)
  obtain ⟨hm₁,hm₂⟩ := singleForkFinal_namedMeetLevels g J i j origins x y a pay
  have hP : Real.sqrt (singleForkReplicaDefectV4 D (pairMeet X.history.original X.first)) *
      Real.sqrt (singleForkReplicaDefectV4 D (pairMeet X.history.original X.second)) = P := by
    have h₁ : pairMeet X.history.original X.first = freeQuantile D (t i) := hm₁
    have h₂ : pairMeet X.history.original X.second = freeQuantile D (t j) := hm₂
    rw [h₁,h₂]
    rfl
  have hEst := singleForkStrictPhysicalVariation J endpoint domain hρ g x y a pay strict
  change (∀ q ∈ C, |F q| ≤ _) ∧ eVariationOn F C ≤ ENNReal.ofReal _ at hEst
  rw [hP] at hEst
  have hE : Monotone E := fun _ _ h => h
  have same (q : SingleForkExterior) : H (E q) = F q := by
    have hi : q.val ∈ physicalInterior := q.property
    change singleForkFinalPhysicalOnLevel J w v q.val = singleForkFinalPhysicalReadout J w v q
    simp only [singleForkFinalPhysicalOnLevel,dite_eq_left hi]
  constructor
  · rintro _ ⟨q,hq,rfl⟩
    change |H (E q)| ≤ P
    rw [same]
    exact hEst.1 q hq
  · change eVariationOn H (E '' C) ≤ _
    calc
      eVariationOn H (E '' C) = eVariationOn (H ∘ E) C :=
        (eVariationOn.comp_eq_of_monotoneOn H E (hE.monotoneOn C)).symm
      _ = eVariationOn F C := eVariationOn.congr (fun q _ => same q)
      _ ≤ _ := hEst.2

end SKUpper.Route
