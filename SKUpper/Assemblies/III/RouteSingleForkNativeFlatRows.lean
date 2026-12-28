module
public import SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
public import SKUpper.Assemblies.III.RouteSingleForkOccupiedCorrector
public import SKUpper.Assemblies.III.RouteSingleForkScheduledRanks
import all SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
import all SKUpper.Assemblies.III.RouteSingleForkOccupiedCount
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal Classical

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open Marked.NativeSchedule

open private singleForkScheduledPayoff_abs from SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
open private nativeRowIndex from SKUpper.Assemblies.III.RouteSingleForkOccupiedCount
open private scalarRow_admissible from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main

variable {D : Trial} {choices : SourceChoices D}
  (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

def singleForkScheduledFlatPayoff (q : Level)
    (t : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ) : ℝ :=
  if hq : q ∈ physicalInterior then
    sourcePrefactor D false * J.payoff g (singleForkScheduledBothFreshReadout choices g)
      (shapePoint ⟨q,hq⟩ J.shapeKey.1 J.shapeKey.2 t)
  else 0

theorem measurable_singleForkScheduledFlatPayoff (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) :
    Measurable (Function.uncurry (singleForkScheduledFlatPayoff g J)) := by
  let rank := Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ
  let _ : MeasurableSpace rank := inferInstanceAs (MeasurableSpace (Fin _ → ℝ))
  let H : Set (Level × rank) := {y | y.1 ∈ physicalInterior}
  have hL : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  have hI : MeasurableSet physicalInterior :=
    (measurableSet_lt measurable_const hL).inter (measurableSet_lt hL measurable_const)
  have hH : MeasurableSet H := measurable_fst hI
  let native (y : H) := shapePoint (⟨y.val.1,y.property⟩ : SingleForkExterior)
    J.shapeKey.1 J.shapeKey.2 y.val.2
  have hnative : Measurable native := by
    let pair := shapePair J.shapeKey.1 J.shapeKey.2
    have hp : Measurable (fun y : H => pair y.val.2) :=
      (shapePair_preserving D J.shapeKey.1 J.shapeKey.2).measurable.comp measurable_subtype_coe.snd
    have hq : Measurable (fun y : H => (⟨y.val.1,y.property⟩ : SingleForkExterior)) :=
      measurable_subtype_coe.fst.subtype_mk
    simpa only [native, shapePoint_eq_pair] using (hq.prodMk hp.fst).prodMk hp.snd
  have hm := J.measurable_payoff g (singleForkScheduledBothFreshReadout choices g)
    (measurable_singleForkScheduledBothFreshReadout g J (scalarRow_admissible D clock mass)
      clock.2.2.2.2.1.monotone.measurable)
  have hTest := (hm.comp hnative).const_mul (sourcePrefactor D false)
  exact hTest.dite measurable_const hH

private theorem singleForkScheduledFlatPayoff_zero (hJ : ¬ J.occupied.Nonempty)
    (q : Level) (w : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ) :
    singleForkScheduledFlatPayoff g J q w = 0 := by
  unfold singleForkScheduledFlatPayoff
  split
  · rename_i hq
    have hOff : shapePoint (⟨q,hq⟩ : SingleForkExterior) J.shapeKey.1 J.shapeKey.2 w ∉
        (J.row g).occupied := fun h => hJ ⟨_,h⟩
    unfold Marked.NativeSchedule.RowIndex.payoff
    rw [indicator_of_notMem hOff, mul_zero]
  · rfl

theorem singleForkSelectedBothFresh_eq_flatRows (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (pruning : CompensatedSourcePrunedRecordLawStatement)
    (B : SingleForkRestoredBindingV4 D) (q : Level) (hq : q ∈ physicalInterior) :
    let _ := Fintype.ofFinite (Marked.NativeSchedule.RowIndex choices singleForkFamily)
    B.source.bothFresh q = ∑ J : Marked.NativeSchedule.RowIndex choices singleForkFamily,
      ∫ w, singleForkScheduledFlatPayoff g J q w
        ∂reservedRankLawV4 D (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) := by
  let _ := Fintype.ofFinite (Marked.NativeSchedule.RowIndex choices singleForkFamily)
  let F := singleForkFamily
  let f := singleForkScheduledBothFreshReadout choices g
  let x : SingleForkExterior := ⟨q,hq⟩
  have hm (J : Marked.NativeSchedule.RowIndex choices F) : Measurable (J.payoff g f) :=
    J.measurable_payoff g f (measurable_singleForkScheduledBothFreshReadout g J
      (scalarRow_admissible D clock mass) clock.2.2.2.2.1.monotone.measurable)
  have hb (J : Marked.NativeSchedule.RowIndex choices F) : ∃ C, ∀ z, |J.payoff g f z| ≤ C :=
    ⟨1536,singleForkScheduledPayoff_abs g clock mass J⟩
  have hEach (J : Marked.NativeSchedule.RowIndex choices F) :
      (∫ w, singleForkScheduledFlatPayoff g J q w
        ∂reservedRankLawV4 D (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)) =
      sourcePrefactor D false * J.integral g f x := by
    simp only [singleForkScheduledFlatPayoff, dite_eq_left hq, integral_const_mul]
    rw [J.integral_shapePayoff g f (hm J) (hb J) x J.shapeKey.1 J.shapeKey.2 (Prod.eta _).symm]
  change B.source.bothFresh q = ∑ J : Marked.NativeSchedule.RowIndex choices F, _
  simp_rw [hEach]
  rw [← Finset.mul_sum, ← nativeValue_eq_sum_rows g F f hm hb x]
  exact (singleForkScheduledBothFresh_eq_realized clock mass pruning B.source choices g x).symm

end SKUpper.Route
