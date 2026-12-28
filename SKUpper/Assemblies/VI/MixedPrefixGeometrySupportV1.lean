module
public import SKUpper.Assemblies.VI.MixedPrefixFixedClockV1
public import SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
import all SKUpper.Assemblies.VI.ReservedPaidSameScalarGeometryV1
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

open Marked.NativeSchedule
open private pairMeet_selfV1 from SKUpper.Assemblies.VI.ReservedPaidSameScalarGeometryV1

variable {D : Trial} {choices : SourceChoices D}
  (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

theorem mixedPrefixClockPayoff_liveV1 (q : Level) (t : MixedPrefixRankSlotV1 J → ℝ)
    (pay : mixedPrefixClockPayoffV1 g J q t ≠ 0) :
    ∃ hq : q ∈ physicalInterior, mixedPrefixOccupiedUnmaskedV1 g J ⟨q,hq⟩ t := by
  have hq : q ∈ physicalInterior := by
    by_contra hn
    exact pay (by simp [mixedPrefixClockPayoffV1,hn])
  let Q : SingleForkExterior := ⟨q,hq⟩
  let z := shapePoint Q J.shapeKey.1 J.shapeKey.2 t
  let X := mixedPrefixScheduledSummandV1 g J Q t
  let read := singleForkScheduledMixedReadout choices g .bothPrefixes
  have hp : J.payoff g read z ≠ 0 := by
    simpa only [mixedPrefixClockPayoffV1,dite_eq_left hq] using pay
  have occ : z ∈ J.occupied := by
    by_contra h
    exact hp (Set.indicator_of_notMem (show z ∉ (J.row g).occupied from h) _)
  refine ⟨hq,occ,?_⟩
  intro mask
  apply hp
  rw [Marked.NativeSchedule.RowIndex.payoff, indicator_of_mem (show z ∈ (J.row g).occupied from occ)]
  change (J.row g).coefficient z *
    (if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X then 0 else
      scalarSourceCumulant D X 0 1 * singleForkPartMomentV4 D X .bothPrefixes) = 0
  rw [ite_eq_left mask, mul_zero]

theorem mixedPrefixNonzeroFixedClockGeometryV1 :
    (∀ q t, mixedPrefixClockPayoffV1 g J q t = 0) ∨
    ∃ (originalFirst : Bool) (i : MixedPrefixRankSlotV1 J) (earlier : Option (MixedPrefixRankSlotV1 J)),
      (∀ j ∈ earlier, j ≠ i) ∧
      ∀ q t, mixedPrefixClockPayoffV1 g J q t ≠ 0 →
        ∃ hq : q ∈ physicalInterior, mixedPrefixOccupiedUnmaskedV1 g J ⟨q,hq⟩ t ∧
          mixedPrefixFixedClockGeometryV1 g J originalFirst i earlier ⟨q,hq⟩ t := by
  rcases mixedPrefixNativeFixedClockGeometryV1 g J with empty | ⟨b,i,j,ne,geo⟩
  · exact Or.inl fun q t => by
      by_contra pay
      obtain ⟨hq,h⟩ := mixedPrefixClockPayoff_liveV1 g J q t pay
      exact empty ⟨q,hq⟩ t h
  · exact Or.inr ⟨b,i,j,ne,fun q t pay => by
      obtain ⟨hq,h⟩ := mixedPrefixClockPayoff_liveV1 g J q t pay
      exact ⟨hq,h,geo ⟨q,hq⟩ t h⟩⟩

theorem mixedPrefixStrictContact_eq_of_unpaidV1
    (q q' : SingleForkExterior) (t t' : MixedPrefixRankSlotV1 J → ℝ)
    (b : Bool) (i j : MixedPrefixRankSlotV1 J) (ne : j ≠ i)
    (h : mixedPrefixFixedClockGeometryV1 g J b i (some j) q t)
    (h' : mixedPrefixFixedClockGeometryV1 g J b i (some j) q' t')
    (unpaid : ∀ k, k ≠ i → t k = t' k) :
    mixedPrefixSharedEntryV1 (mixedPrefixScheduledSummandV1 g J q t) =
      mixedPrefixSharedEntryV1 (mixedPrefixScheduledSummandV1 g J q' t') := by
  have hc := h.2.2.2.1
  have hc' := h'.2.2.2.1
  exact hc.trans ((congrArg (fun r => (freeQuantile D r : Level)) (unpaid j ne)).trans hc'.symm)

theorem mixedPrefixSharedEntry_swapV1 {H : HistoryTree 2} (X : ConnectedSummand H) :
    min (pairMeet X.history.original (X.second.1,X.first.1))
      (min (pairMeet X.history.original X.second) (pairMeet X.history.original X.first)) =
      mixedPrefixSharedEntryV1 X := by
  rw [mixedPrefixCrossMeet_swapV1, min_comm (pairMeet X.history.original X.second)]
  rfl

theorem mixedPrefixCommonPath_iffV1 {H : HistoryTree 2} (X : ConnectedSummand H) :
    (∃ stem : Fin X.arity,
      pairMeet X.history.original X.first ≤ pairMeet X.history.original (X.first.1,stem) ∧
      pairMeet X.history.original X.second ≤ pairMeet X.history.original (X.second.1,stem)) ↔
    min (pairMeet X.history.original X.first) (pairMeet X.history.original X.second) ≤
      mixedPrefixCrossMeetV1 X := by
  let G := X.history.original
  let q := pairMeet G X.first
  let r := pairMeet G X.second
  change (∃ stem : Fin X.arity, q ≤ pairMeet G (X.first.1,stem) ∧
    r ≤ pairMeet G (X.second.1,stem)) ↔ min q r ≤ mixedPrefixCrossMeetV1 X
  constructor
  · rintro ⟨stem,hq,hr⟩
    have h := pairMeet_three_lower G X.first.1 stem X.second.1
    have rev : pairMeet G (stem,X.second.1) = pairMeet G (X.second.1,stem) :=
      Marked.meetLevel_commV3 _ _ _ _
    rw [rev] at h
    exact (min_le_min hq hr).trans h
  · intro h
    by_cases le : q ≤ r
    · refine ⟨X.second.1,?_ ,?_⟩
      · rw [min_eq_left le] at h
        exact h
      · rw [pairMeet_selfV1]
        exact r.property.2
    · have le' : r ≤ q := le_of_lt (lt_of_not_ge le)
      refine ⟨X.first.1,?_ ,?_⟩
      · rw [pairMeet_selfV1]
        exact q.property.2
      · rw [mixedPrefixCrossMeet_swapV1]
        rw [min_eq_right le'] at h
        exact h

end SKUpper.Route
