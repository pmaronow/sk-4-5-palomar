module
public import SKUpper.Assemblies.VI.MixedPrefixFixedLawSectionsV1
public import SKUpper.Assemblies.VI.MixedPrefixCoefficientBorelV1

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace SKUpper.Route
open Marked.NativeSchedule

set_option maxHeartbeats 800000 in

theorem mixedPrefixSignedPhysicalSectionV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {choices : SourceChoices D} (g : AllGeometry choices) (J : RowIndex choices singleForkFamily)
    (originalFirst : Bool) (slot : MixedPrefixRankSlotV1 J)
    (earlier : Option (MixedPrefixRankSlotV1 J)) (ne : ∀ j ∈ earlier, j ≠ slot)
    (geom : ∀ q t, mixedPrefixOccupiedUnmaskedV1 g J q t →
      mixedPrefixFixedClockGeometryV1 g J originalFirst slot earlier q t)
    (v : MixedPrefixRankSlotV1 J → ℝ) :
    ∃ (Ω : ReservedMeasuredTypeV2) (P : ProbabilityMeasure Ω.carrier)
      (original fresh : Ω.carrier → Sample D),
      Measurable original ∧ (P : Measure Ω.carrier).map original = physicalLaw D ∧
      Measurable fresh ∧ (P : Measure Ω.carrier).map fresh = physicalLaw D ∧
      ∀ q : Level,
        (fun w => scheduledPrefixRow g J q (Function.update v slot w)) =ᵐ[freeRanks D.s]
          fun w => mixedPrefixPaidCoefficient g J slot v q w *
            (∫ x, centeredSelf D q (original x) * centeredSelf D (freeQuantile D w) (fresh x)
              ∂(P : Measure Ω.carrier)) := by
  obtain ⟨Ω,P,original,fresh,hmO,hO,hmF,hF,read⟩ :=
    mixedPrefixFixedLaw_onSectionV1 g J dom originalFirst slot earlier ne geom v
  refine ⟨Ω,P,original,fresh,hmO,hO,hmF,hF,?_⟩
  intro q
  by_cases hq : q ∈ physicalInterior
  · let hQ : SingleForkExterior := ⟨q,hq⟩
    have onRank : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
    filter_upwards [scheduledPrefixRow_update_ae_eq_paidCoefficient_mul g J slot v hQ, onRank] with w hw hW
    let t := Function.update v slot w
    let z := shapePoint hQ J.shapeKey.1 J.shapeKey.2 t
    let X := mixedPrefixScheduledSummandV1 g J hQ t
    change scheduledPrefixRow g J q t = mixedPrefixPaidCoefficient g J slot v q w *
      singleForkPartMomentV4 D X .bothPrefixes at hw
    have hWgt : mixedPrefixPaidCoefficient g J slot v q w =
        mixedPrefixScheduledCoefficient g J hQ t :=
      mixedPrefixPaidCoefficient_eq_raw g J slot v hQ hW
    rw [hw]
    by_cases h : mixedPrefixOccupiedUnmaskedV1 g J hQ t
    · rw [read hQ w h]
    · have hc : mixedPrefixScheduledCoefficient g J hQ t = 0 := by
        by_cases ho : z ∈ J.occupied
        · have hm : singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X := by
            by_contra nh
            exact h ⟨ho,nh⟩
          change (if z ∈ J.occupied then
            if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X then 0 else _ else 0) = 0
          rw [ite_eq_left ho, ite_eq_left hm]
        · change (if z ∈ J.occupied then _ else 0) = 0
          rw [ite_eq_right ho]
      rw [hWgt,hc,zero_mul,zero_mul]
  · filter_upwards [] with w
    rw [scheduledPrefixRow, dite_eq_right hq, mixedPrefixPaidCoefficient, dite_eq_right hq, zero_mul]

end SKUpper.Route
