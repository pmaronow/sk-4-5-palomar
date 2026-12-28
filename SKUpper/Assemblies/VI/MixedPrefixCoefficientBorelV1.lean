module
public import SKUpper.Assemblies.VI.MixedPrefixPaidCoefficientV1
public import SKUpper.Definitions.Local.II.RankProjection
import all SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
import all SKUpper.Assemblies.VI.ReservedScheduledRankVariationV1

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace SKUpper.Route
open Marked.NativeSchedule

open private measurable_rowScalar from SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
open private rankVariation_of_zeroExtended from SKUpper.Assemblies.VI.ReservedScheduledRankVariationV1

variable {D : Trial} {choices : SourceChoices D}
  (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

theorem measurable_mixedPrefixNativeLiveScalar
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) :
    Measurable (fun z : J.occupied => (J.row g).coefficient z.val *
      scalarSourceCumulant D (nativeRowActualSummand J g z.val) 0 1) := by
  have hc (z : J.occupied) : (J.row g).coefficient z.val = J.coefficient (J.lift z) :=
    (congrArg (J.row g).coefficient (J.flatten_lift z).symm).trans
      (J.row_coefficient_flatten g _ (J.lift_support z).1)
  have hs (z : J.occupied) :
      scalarSourceCumulant D (nativeRowActualSummand J g z.val) 0 1 =
        scalarSourceCumulant D (nativeRowFixedScalarSummand J z) 0 1 := by
    simp only [scalarSourceCumulant,nativeRow_scalarPairMoment_eq_fixedSummand J g z]
  simp_rw [hc,hs]
  have hScalar := (measurable_rowScalar J (responseScalarRow_admissibleV5 D clock mass)
      clock.2.2.2.2.1.monotone.measurable).comp J.measurable_lift
  exact (J.measurable_coefficient.comp J.measurable_lift).mul hScalar

private theorem nativeScalarMask_measurable
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) :
    Measurable (fun z : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ) =>
      let X := nativeRowActualSummand J g z
      if z ∈ J.occupied then
        if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 z.1.1.val X then 0 else
          (J.row g).coefficient z * scalarSourceCumulant D X 0 1
      else 0) := by
  let q := J.firstCell.ref.val.1
  let T := nativeRowTemplateScalarSummand J q
  let exclude := singleForkDrawnV4 T = true ∨
    singleForkTaggedV4 (pairMeet T.history.original (T.original 0,T.original 1)) T
  have hmask (z : J.occupied) :
      (singleForkDrawnV4 (nativeRowActualSummand J g z.val) = true ∨
        singleForkTaggedV4 z.val.1.1.val (nativeRowActualSummand J g z.val)) ↔ exclude := by
    obtain ⟨hD,hT⟩ := mixedPrefixNative_masks_eq_template g J z
    change singleForkDrawnV4 (nativeRowActualSummand J g z.val) = singleForkDrawnV4 T at hD
    change singleForkTaggedV4 z.val.1.1.val (nativeRowActualSummand J g z.val) ↔
      singleForkTaggedV4 (pairMeet T.history.original (T.original 0,T.original 1)) T at hT
    exact or_congr (by rw [hD]) hT
  let F : J.occupied → ℝ := fun z => if exclude then 0 else
    (J.row g).coefficient z.val * scalarSourceCumulant D (nativeRowActualSummand J g z.val) 0 1
  have hf : Measurable F := by
    by_cases h : exclude
    · simp [F,h]
    · simpa [F,h] using measurable_mixedPrefixNativeLiveScalar g J clock mass
  have eq : (fun z : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ) =>
      let X := nativeRowActualSummand J g z
      if z ∈ J.occupied then
        if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 z.1.1.val X then 0 else
          (J.row g).coefficient z * scalarSourceCumulant D X 0 1
      else 0) = fun z => if hz : z ∈ J.occupied then F ⟨z,hz⟩ else 0 := by
    funext z
    by_cases hz : z ∈ J.occupied
    · simp only [ite_eq_left hz,dite_eq_left hz]
      exact if_congr (hmask ⟨z,hz⟩) rfl rfl
    · simp [hz]
  rw [eq]
  exact hf.dite measurable_const J.measurableSet_occupied

theorem measurable_mixedPrefixScheduledCoefficient
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) :
    Measurable (Function.uncurry (mixedPrefixScheduledCoefficient g J)) := by
  let shape := fun y : SingleForkExterior × (Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ) => shapePoint y.1 J.shapeKey.1 J.shapeKey.2 y.2
  have hRank := (shapePair_preserving D J.shapeKey.1 J.shapeKey.2).measurable.comp
    (measurable_snd : Measurable (Prod.snd : SingleForkExterior × (Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ) → (Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ)))
  have hm : Measurable shape := by
    simp_rw [shape,shapePoint_eq_pair]
    exact (measurable_fst.prodMk hRank.fst).prodMk hRank.snd
  exact (nativeScalarMask_measurable g J clock mass).comp hm

theorem measurable_mixedPrefixScheduledCoefficient_update
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (slot : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)) (other : (Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ)) :
    Measurable (Function.uncurry
      (fun q w => mixedPrefixScheduledCoefficient g J q (Function.update other slot w))) := by
  have hUpdate : Measurable (fun p : SingleForkExterior × ℝ => Function.update other slot p.2) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j = slot
    · subst j
      simpa only [Function.update_self] using
        (measurable_snd : Measurable (Prod.snd : SingleForkExterior × ℝ → ℝ))
    · simpa only [Function.update_of_ne hj] using
        (measurable_const (a := other j) : Measurable (fun _ : SingleForkExterior × ℝ => other j))
  exact (measurable_mixedPrefixScheduledCoefficient g J clock mass).comp
    (measurable_fst.prodMk hUpdate)

def mixedPrefixPaidCoefficient
    (slot : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)) (other : (Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ))
    (q : Level) (w : ℝ) : ℝ :=
  if hq : q ∈ physicalInterior then
    (Ioo 0 (1-D.s)).indicator
      (fun r => mixedPrefixScheduledCoefficient g J ⟨q,hq⟩ (Function.update other slot r)) w
  else 0

theorem mixedPrefixPaidCoefficient_eq_raw
    (slot : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)) (other : (Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ))
    (q : SingleForkExterior) {w : ℝ} (hw : w ∈ Ioo 0 (1-D.s)) :
    mixedPrefixPaidCoefficient g J slot other q.val w =
      mixedPrefixScheduledCoefficient g J q (Function.update other slot w) := by
  have hq : q.val ∈ physicalInterior := q.property
  rw [mixedPrefixPaidCoefficient,dite_eq_left hq,indicator_of_mem hw]

theorem mixedPrefixPaidCoefficient_ae_eq_raw
    (slot : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)) (other : (Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ))
    (q : SingleForkExterior) :
    mixedPrefixPaidCoefficient g J slot other q.val =ᵐ[freeRanks D.s]
      fun w => mixedPrefixScheduledCoefficient g J q (Function.update other slot w) := by
  have hw : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hw] with w h
  exact mixedPrefixPaidCoefficient_eq_raw g J slot other q h

theorem scheduledPrefixRow_update_ae_eq_paidCoefficient_mul
    (slot : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount))
    (other : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ)
    (q : SingleForkExterior) :
    (fun w => scheduledPrefixRow g J q.val (Function.update other slot w)) =ᵐ[freeRanks D.s]
      fun w => mixedPrefixPaidCoefficient g J slot other q.val w *
        singleForkPartMomentV4 D (nativeRowActualSummand J g
          (shapePoint q J.shapeKey.1 J.shapeKey.2 (Function.update other slot w))) .bothPrefixes := by
  filter_upwards [mixedPrefixPaidCoefficient_ae_eq_raw g J slot other q] with w hw
  rw [scheduledPrefixRow_eq_coefficient_mul g J q,hw]

theorem measurable_mixedPrefixPaidCoefficient
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (slot : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)) (other : (Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ)) :
    Measurable (Function.uncurry (mixedPrefixPaidCoefficient g J slot other)) := by
  let region : Set (Level × ℝ) := {p | p.1 ∈ physicalInterior}
  have hInterior : MeasurableSet physicalInterior :=
    measurable_subtype_coe (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))
  have hRegion : MeasurableSet region := measurable_fst hInterior
  have hClock : Measurable (fun z : region => (⟨z.val.1,z.property⟩ : SingleForkExterior)) :=
    measurable_subtype_coe.fst.subtype_mk
  let value := fun z : region => mixedPrefixScheduledCoefficient g J
    (⟨z.val.1,z.property⟩ : SingleForkExterior) (Function.update other slot z.val.2)
  have hValue : Measurable value :=
    (measurable_mixedPrefixScheduledCoefficient_update g J clock mass slot other).comp
      (hClock.prodMk measurable_subtype_coe.snd)
  have hMasked := hValue.indicator (measurable_subtype_coe.snd (measurableSet_Ioo
    (a := (0:ℝ)) (b := 1-D.s)))
  exact hMasked.dite measurable_const hRegion

theorem mixedPrefixPaidCoefficient_rankCoefficientOn
    (rows : RowKernelStatement)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (slot : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)) (other : (Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ)) :
    RankCoefficientOn D Set.univ (mixedPrefixPaidCoefficient g J slot other) 31488 := by
  refine ⟨MeasurableSet.univ,measurable_mixedPrefixPaidCoefficient g J clock mass slot other,?_,?_⟩
  · intro q w h
    have out : w ∉ Ioo 0 (1-D.s) := h.resolve_left (by simp)
    unfold mixedPrefixPaidCoefficient
    split
    · exact indicator_of_notMem out _
    · rfl
  have bounds (q : Level) :
      (∀ w, |mixedPrefixPaidCoefficient g J slot other q w| ≤ 384) ∧
        eVariationOn (mixedPrefixPaidCoefficient g J slot other q) univ ≤ 31104 := by
    by_cases hq : q ∈ physicalInterior
    · have he : mixedPrefixPaidCoefficient g J slot other q =
          (Ioo 0 (1-D.s)).indicator (fun w =>
            mixedPrefixScheduledCoefficient g J ⟨q,hq⟩ (Function.update other slot w)) := by
        funext w
        rw [mixedPrefixPaidCoefficient,dite_eq_left hq]
      rw [he]
      exact mixedPrefixScheduledCoefficient_paid_bounds rows clock mass g J
        ⟨q,hq⟩ (Ioo 0 (1-D.s)) ordConnected_Ioo slot other
    · have he : mixedPrefixPaidCoefficient g J slot other q = 0 := by
        funext w
        rw [mixedPrefixPaidCoefficient,dite_eq_right hq]
        rfl
      rw [he]
      simp [eVariationOn]
  have h := rankVariation_of_zeroExtended (f := mixedPrefixPaidCoefficient g J slot other)
    (A := 384) (V := 31104) (by norm_num) (by norm_num) (fun q => (bounds q).1)
    (fun q => by simpa using (bounds q).2)
  norm_num at h
  exact h

end SKUpper.Route
