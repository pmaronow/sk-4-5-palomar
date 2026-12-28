module
public import SKUpper.Assemblies.VI.MixedPrefixGeometrySupportV1
public import SKUpper.Assemblies.VI.MixedPrefixPhysicalV1

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace SKUpper.Route

open Marked.NativeSchedule

private theorem clockOrder_meets {H : HistoryTree 2} {X : ConnectedSummand H}
    {q r : Level} {b : Bool} {n : ℕ} {w : ℝ}
    (h : mixedPrefixClockOrderV1 X q b n w r) :
    pairMeet X.history.original X.first = (if b then q else r) ∧
      pairMeet X.history.original X.second = (if b then r else q) := by
  cases b
  · exact ⟨h.2.2,h.1.1⟩
  · exact ⟨h.1.1,h.2.2⟩

private theorem min_clockOrder_meets {H : HistoryTree 2} {X : ConnectedSummand H}
    {q r : Level} {b : Bool} {n : ℕ} {w : ℝ}
    (h : mixedPrefixClockOrderV1 X q b n w r) :
    min (pairMeet X.history.original X.first) (pairMeet X.history.original X.second) =
      min q r := by
  obtain ⟨h₁,h₂⟩ := clockOrder_meets h
  rw [h₁,h₂]
  cases b <;> simp [min_comm]

theorem mixedPrefixFixedLaw_onSectionV1 {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)
    {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    (originalFirst : Bool) (i : MixedPrefixRankSlotV1 J) (earlier : Option (MixedPrefixRankSlotV1 J))
    (ne : ∀ j ∈ earlier, j ≠ i)
    (geom : ∀ q t, mixedPrefixOccupiedUnmaskedV1 g J q t →
      mixedPrefixFixedClockGeometryV1 g J originalFirst i earlier q t)
    (v : MixedPrefixRankSlotV1 J → ℝ) :
    ∃ (Ω : ReservedMeasuredTypeV2) (P : ProbabilityMeasure Ω.carrier) (original fresh : Ω.carrier → Sample D),
      Measurable original ∧ (P : Measure Ω.carrier).map original = physicalLaw D ∧
      Measurable fresh ∧ (P : Measure Ω.carrier).map fresh = physicalLaw D ∧
      ∀ q w, mixedPrefixOccupiedUnmaskedV1 g J q (Function.update v i w) →
        singleForkPartMomentV4 D
          (mixedPrefixScheduledSummandV1 g J q (Function.update v i w)) .bothPrefixes =
          ∫ x, centeredSelf D q.val (original x) * centeredSelf D (freeQuantile D w) (fresh x)
            ∂(P : Measure Ω.carrier) := by
  let Ω₀ : ReservedMeasuredTypeV2 := ⟨Sample D,inferInstance⟩
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ (oldTimeBound D)
  let P₀ : ProbabilityMeasure Ω₀.carrier := ⟨physicalLaw D,inferInstance⟩
  have hId : (P₀ : Measure Ω₀.carrier).map (id : Ω₀.carrier → Sample D) = physicalLaw D :=
    Measure.map_id
  cases earlier with
  | none =>
    refine ⟨Ω₀,P₀,id,id,measurable_id,hId,measurable_id,hId,?_⟩
    intro q w openRow
    let t := Function.update v i w
    let X := mixedPrefixScheduledSummandV1 g J q t
    let r : Level := freeQuantile D w
    have hi : t i = w := Function.update_self i w v
    have geo := geom q t openRow
    have hOrder : mixedPrefixClockOrderV1 X q.val originalFirst (singleForkRowRankName J i) w r := by
      simpa only [hi] using geo.1
    have hContact : min q.val r ≤ mixedPrefixCrossMeetV1 X := by
      simpa only [hi] using geo.2.1
    have hMeet : min (pairMeet X.history.original X.first) (pairMeet X.history.original X.second) ≤
        mixedPrefixCrossMeetV1 X := by
      rw [min_clockOrder_meets hOrder]
      exact hContact
    have h := singleForkPrefixMoment_eq_physicalSpineV1 dom X hMeet
    obtain ⟨h₁,h₂⟩ := clockOrder_meets hOrder
    change singleForkPartMomentV4 D X .bothPrefixes =
      ∫ x, centeredSelf D q.val x * centeredSelf D r x ∂physicalLaw D
    rw [h,h₁,h₂]
    cases originalFirst <;> simp [mul_comm]
  | some j =>
    let c : Level := freeQuantile D (v j)
    have hji : j ≠ i := ne j (by simp)
    have clocks (q : SingleForkExterior) (w : ℝ)
        (openRow : mixedPrefixOccupiedUnmaskedV1 g J q (Function.update v i w)) :
        let X := mixedPrefixScheduledSummandV1 g J q (Function.update v i w)
        mixedPrefixCrossMeetV1 X = c ∧
          mixedPrefixClockOrderV1 X q.val originalFirst (singleForkRowRankName J i) w (freeQuantile D w) := by
      intro X
      let t := Function.update v i w
      have hi : t i = w := Function.update_self i w v
      have hj : t j = v j := Function.update_of_ne hji w v
      have geo := geom q t openRow
      exact ⟨by simpa only [hj] using geo.2.2.1,by simpa only [hi] using geo.1⟩
    by_cases openSection : ∃ (q : SingleForkExterior) (w : ℝ),
        mixedPrefixOccupiedUnmaskedV1 g J q (Function.update v i w)
    · obtain ⟨q₀,w₀,live₀⟩ := openSection
      let μ := nativePhysicalPairKernel D c
      let X₀ := mixedPrefixScheduledSummandV1 g J q₀ (Function.update v i w₀)
      have e : mixedPrefixCrossMeetV1 X₀ = c := (clocks q₀ w₀ live₀).1
      have pointLaw := singleForkPrefixMoment_eq_physicalPairV1 dom X₀
      change (nativePhysicalPairKernel D (mixedPrefixCrossMeetV1 X₀)).map Prod.fst = physicalLaw D ∧
        (nativePhysicalPairKernel D (mixedPrefixCrossMeetV1 X₀)).map Prod.snd = physicalLaw D ∧ _ at pointLaw
      rw [e] at pointLaw
      obtain ⟨hFst,hSnd,_⟩ := pointLaw
      have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
        (measurable_fst : Measurable (Prod.fst : Sample D × Sample D → Sample D)).aemeasurable).1
          (hFst ▸ (inferInstance : IsProbabilityMeasure (physicalLaw D)))
      let Ω : ReservedMeasuredTypeV2 := ⟨Sample D × Sample D,inferInstance⟩
      let P : ProbabilityMeasure Ω.carrier := ⟨μ,hμ⟩
      let original : Ω.carrier → Sample D := if originalFirst then Prod.fst else Prod.snd
      let fresh : Ω.carrier → Sample D := if originalFirst then Prod.snd else Prod.fst
      refine ⟨Ω,P,original,fresh,?_ ,?_ ,?_ ,?_ ,?_⟩
      · cases originalFirst
        · exact measurable_snd
        · exact measurable_fst
      · change μ.map original = _
        cases originalFirst
        · exact hSnd
        · exact hFst
      · cases originalFirst
        · exact measurable_fst
        · exact measurable_snd
      · change μ.map fresh = _
        cases originalFirst
        · exact hFst
        · exact hSnd
      · intro q w live
        let X := mixedPrefixScheduledSummandV1 g J q (Function.update v i w)
        let r : Level := freeQuantile D w
        obtain ⟨e,order⟩ := clocks q w live
        obtain ⟨h₁,h₂⟩ := clockOrder_meets order
        have h := (singleForkPrefixMoment_eq_physicalPairV1 dom X).2.2
        change singleForkPartMomentV4 D X .bothPrefixes =
          ∫ x, centeredSelf D (pairMeet X.history.original X.first) x.1 *
            centeredSelf D (pairMeet X.history.original X.second) x.2
            ∂nativePhysicalPairKernel D (mixedPrefixCrossMeetV1 X) at h
        change singleForkPartMomentV4 D X .bothPrefixes =
          ∫ x, centeredSelf D q.val (original x) * centeredSelf D r (fresh x) ∂μ
        rw [h,e,h₁,h₂]
        cases originalFirst <;> simp [original,fresh,mul_comm,μ,r]
    · exact ⟨Ω₀,P₀,id,id,measurable_id,hId,measurable_id,hId,
        fun q w live => (openSection ⟨q,w,live⟩).elim⟩

end SKUpper.Route
