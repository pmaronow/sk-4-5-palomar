module
public import SKUpper.Assemblies.III.RouteSingleForkFinalClock
public import SKUpper.Assemblies.III.RouteSingleForkClockCoefficient
public import SKUpper.Assemblies.III.RouteSingleForkNativeFlatRows
import all SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
open scoped Classical

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open Marked.NativeSchedule
open private payoff_of_heq from SKUpper.Assemblies.III.RouteSingleForkScheduledReadout

variable {D : Trial} {choices : SourceChoices D}
  (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

def singleForkFinalReadout (w v : ℝ × ℝ) (q : Level) : ℝ :=
  if hq : q ∈ physicalInterior then
    let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v ⟨q,hq⟩)
    if singleForkDrawnV4 X then sourcePrefactor D false * singleForkRawTestV4 (D := D) X else 0
  else 0

private theorem finalFiberAt_eq_lift (w v : ℝ × ℝ) (q : SingleForkExterior)
    (h : ((q,w),v) ∈ J.occupied) :
    singleForkFinalFiberAt J w v q = J.lift ⟨_,h⟩ := by
  have hq : q ∈ singleForkScheduledClockCell J w v :=
    ⟨J.lift ⟨_,h⟩,J.flatten_lift ⟨_,h⟩⟩
  have e := (singleForkFinalFiberAt_flatten J w v hq).trans (J.flatten_lift ⟨_,h⟩).symm
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst e)
  · change (J.flatten (singleForkFinalFiberAt J w v q)).2 = (J.flatten (J.lift ⟨_,h⟩)).2
    exact congrArg Prod.snd e

theorem singleForkScheduledFlatPayoff_eq_finalReadout
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (q : Level) :
    let w := shapeParams J.shapeKey.1 x
    let v := shapeParams J.shapeKey.2 y
    singleForkScheduledFlatPayoff g J q (reservedRankAppendV4 _ _ (x,y)) =
      singleForkScheduledClockWeight g J w v q * singleForkFinalReadout J w v q := by
  intro w v
  by_cases hq : q ∈ physicalInterior
  · let Q : SingleForkExterior := ⟨q,hq⟩
    let z := ((Q,w),v)
    have hq' : q ∈ Ioo (0 : Level) 1 := hq
    unfold singleForkScheduledFlatPayoff singleForkScheduledClockWeight
    rw [dite_eq_left hq,dite_eq_left hq',shapePoint_append]
    change sourcePrefactor D false * J.payoff g (singleForkScheduledBothFreshReadout choices g) z =
      J.occupied.indicator (fun p => (J.row g).coefficient p) z * singleForkFinalReadout J w v q
    by_cases hz : z ∈ J.occupied
    · have hz' : z ∈ (J.row g).occupied := hz
      rw [RowIndex.payoff, indicator_of_mem hz',indicator_of_mem hz,singleForkFinalReadout,dite_eq_left hq]
      let p := J.lift ⟨z,hz⟩
      let row := J.row g
      let A := (singleForkScheduledChoice choices g Q).val
      let X := A.summand (row.firstMove Q w) (row.secondMove Q w v)
      have e := J.flatten_lift ⟨z,hz⟩
      have hp := J.lift_support ⟨z,hz⟩
      have read :
          (if singleForkDrawnV4 X then singleForkRawTestV4 (D := D) X else 0) =
          (if singleForkDrawnV4 (singleForkFinalSummand J p) then singleForkRawTestV4 (D := D) (singleForkFinalSummand J p) else 0) := by
        let readAt (y : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
          singleForkScheduledBothFreshReadout choices g y.1.1
            (row.firstMove y.1.1 y.1.2) (row.secondMove y.1.1 y.1.2 y.2)
        change readAt z = _
        exact (congrArg readAt e.symm).trans
          (payoff_of_heq (J.row_firstAppend_flatten g p hp.1)
            (J.row_secondAppend_flatten g p hp.1 hp.2.1))
      change sourcePrefactor D false * (row.coefficient z *
        (if singleForkDrawnV4 X then singleForkRawTestV4 (D := D) X else 0)) = _
      rw [read, finalFiberAt_eq_lift J w v Q hz]
      change sourcePrefactor D false * (row.coefficient z * (if singleForkDrawnV4 (singleForkFinalSummand J p)
        then singleForkRawTestV4 (D := D) (singleForkFinalSummand J p) else 0)) =
        row.coefficient z * (if singleForkDrawnV4 (singleForkFinalSummand J p)
          then sourcePrefactor D false * singleForkRawTestV4 (D := D) (singleForkFinalSummand J p) else 0)
      split <;> ring
    · have hz' : z ∉ (J.row g).occupied := hz
      rw [RowIndex.payoff,indicator_of_notMem hz',indicator_of_notMem hz,mul_zero,zero_mul]
  · have hq' : q ∉ Ioo (0 : Level) 1 := hq
    simp only [singleForkScheduledFlatPayoff,singleForkScheduledClockWeight,dite_eq_right hq,
      dite_eq_right hq',zero_mul]

end SKUpper.Route
