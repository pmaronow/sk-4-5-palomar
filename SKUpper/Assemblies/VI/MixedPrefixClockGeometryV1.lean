module
public import SKUpper.Route.MixedExteriorRows
public import SKUpper.Assemblies.III.RouteSingleForkMixedRankOrigin
public import SKUpper.Assemblies.III.RouteSingleForkScheduledRanks
import all SKUpper.Assemblies.III.RouteSingleForkScheduledRanks
public import SKUpper.MarkedAdapters.NativeThermalDepartureV3
import all SKUpper.Assemblies.VI.ReservedPaidSameScalarGeometryV1
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace SKUpper.Route

open Marked.NativeSchedule
open private pairMeet_selfV1 from SKUpper.Assemblies.VI.ReservedPaidSameScalarGeometryV1
open private row_coefficient_ne from SKUpper.Assemblies.III.RouteSingleForkScheduledRanks

def mixedPrefixCrossMeetV1 {H : HistoryTree 2} (X : ConnectedSummand H) : Level :=
  pairMeet X.history.original (X.first.1, X.second.1)

def mixedPrefixSharedEntryV1 {H : HistoryTree 2} (X : ConnectedSummand H) : Level :=
  min (mixedPrefixCrossMeetV1 X)
    (min (pairMeet X.history.original X.first) (pairMeet X.history.original X.second))

theorem mixedPrefixCrossMeet_swapV1 {H : HistoryTree 2} (X : ConnectedSummand H) :
    pairMeet X.history.original (X.second.1, X.first.1) = mixedPrefixCrossMeetV1 X := by
  unfold mixedPrefixCrossMeetV1 pairMeet
  exact Marked.meetLevel_commV3 _ _ _ _

private theorem mixedOrigin_cases {D : Trial} {q : Level}
    (A : singleForkAppendsChoice D q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (pu : u.coefficient D A.val.base.skeleton ≠ 0)
    (pv : v.coefficient D (u.apply A.val.first).after.skeleton ≠ 0)
    (mixed : ¬ (singleForkDrawnV4 (A.val.summand u v) = true ∨
      singleForkTaggedV4 q (A.val.summand u v))) :
    let X := A.val.summand u v
    ∃ (name : ℕ) (w : ℝ),
      (atOriginalTag X.history X.first q ∧ X.history.testedOrigin X.second = .drawn name w) ∨
      (atOriginalTag X.history X.second q ∧ X.history.testedOrigin X.first = .drawn name w) := by
  intro X
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  have h₁ : X.first.1 ≠ X.first.2 := fun eq => U.distinct (V.keep.spin_injective eq)
  have h₂ : X.second.1 ≠ X.second.2 := V.distinct
  rcases singleForkPaidOrigin A u v pu pv X.first h₁ with h | ⟨n,w,h,_,_⟩
  · rcases singleForkPaidOrigin A u v pu pv X.second h₂ with h' | ⟨n,w,h',_,_⟩
    · exact (mixed (Or.inr ⟨h,h'⟩)).elim
    · exact ⟨n,w,Or.inl ⟨h,h'⟩⟩
  · rcases singleForkPaidOrigin A u v pu pv X.second h₂ with h' | ⟨n',w',h',_,_⟩
    · exact ⟨n,w,Or.inr ⟨h',h⟩⟩
    · apply (mixed (Or.inl ?_)).elim
      change (isDrawn (X.history.testedOrigin X.first) &&
        isDrawn (X.history.testedOrigin X.second)) = true
      rw [h,h']
      rfl

variable {D : Trial} {choices : SourceChoices D}
  (g : AllGeometry choices) (J : RowIndex choices singleForkFamily)

def mixedPrefixScheduledSummandV1 (q : SingleForkExterior)
    (t : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ) :
    ConnectedSummand ((singleForkScheduledChoice choices g q).val.base) :=
  let z := shapePoint q J.shapeKey.1 J.shapeKey.2 t
  let A := (singleForkScheduledChoice choices g q).val
  A.summand ((J.row g).firstMove q z.1.2) ((J.row g).secondMove q z.1.2 z.2)

def mixedPrefixClockPayoffV1 (q : Level)
    (t : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ) : ℝ :=
  if hq : q ∈ physicalInterior then
    J.payoff g (singleForkScheduledMixedReadout choices g .bothPrefixes)
      (shapePoint (⟨q,hq⟩ : SingleForkExterior) J.shapeKey.1 J.shapeKey.2 t)
  else 0

theorem mixedPrefixOccupiedClockGeometryV1 (q : SingleForkExterior)
    (t : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ)
    (hz : shapePoint q J.shapeKey.1 J.shapeKey.2 t ∈ J.occupied)
    (mixed : ¬ (singleForkDrawnV4 (mixedPrefixScheduledSummandV1 g J q t) = true ∨
      singleForkTaggedV4 q.val (mixedPrefixScheduledSummandV1 g J q t))) :
    let X := mixedPrefixScheduledSummandV1 g J q t
    ∃ i : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
      let r : Level := freeQuantile D (t i)
      ((atOriginalTag X.history X.first q.val ∧
          X.history.testedOrigin X.second = .drawn (singleForkRowRankName J i) (t i) ∧
          pairMeet X.history.original X.second = r) ∨
       (atOriginalTag X.history X.second q.val ∧
          X.history.testedOrigin X.first = .drawn (singleForkRowRankName J i) (t i) ∧
          pairMeet X.history.original X.first = r)) ∧
      ((min q.val r ≤ mixedPrefixCrossMeetV1 X ∧ mixedPrefixSharedEntryV1 X = min q.val r) ∨
       ∃ j : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount), j ≠ i ∧
          X.history.testedOrigin (X.first.1, X.second.1) =
            .drawn (singleForkRowRankName J j) (t j) ∧
          mixedPrefixCrossMeetV1 X = freeQuantile D (t j) ∧
          mixedPrefixSharedEntryV1 X = freeQuantile D (t j) ∧
          (freeQuantile D (t j) : Level) < min q.val r) := by
  intro X
  let z := shapePoint q J.shapeKey.1 J.shapeKey.2 t
  let A := singleForkScheduledChoice choices g q
  let u := (J.row g).firstMove q z.1.2
  let v := (J.row g).secondMove q z.1.2 z.2
  have hc : u.coefficient D A.val.base.skeleton *
    v.coefficient D (u.apply A.val.first).after.skeleton ≠ 0 :=
    row_coefficient_ne J g z hz
  have m : ¬ (singleForkDrawnV4 (A.val.summand u v) = true ∨
      singleForkTaggedV4 q.val (A.val.summand u v)) := mixed
  obtain ⟨n,w,arr⟩ := mixedOrigin_cases A u v (left_ne_zero_of_mul hc) (right_ne_zero_of_mul hc) m
  have onRank := singleForkScheduledOriginAtRank J g q t hz
  have names :
      ∃ i : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
        ((atOriginalTag X.history X.first q.val ∧
            X.history.testedOrigin X.second = .drawn (singleForkRowRankName J i) (t i) ∧
            pairMeet X.history.original X.second = freeQuantile D (t i)) ∨
         (atOriginalTag X.history X.second q.val ∧
            X.history.testedOrigin X.first = .drawn (singleForkRowRankName J i) (t i) ∧
            pairMeet X.history.original X.first = freeQuantile D (t i))) := by
    rcases arr with ⟨hO,hR⟩ | ⟨hO,hR⟩
    · obtain ⟨i,hn,hw,hm⟩ := onRank X.second hR
      exact ⟨i,Or.inl ⟨hO,by rw [hn,hw]; exact hR,hm⟩⟩
    · obtain ⟨i,hn,hw,hm⟩ := onRank X.first hR
      exact ⟨i,Or.inr ⟨hO,by rw [hn,hw]; exact hR,hm⟩⟩
  obtain ⟨i,hi⟩ := names
  let r : Level := freeQuantile D (t i)
  have cmp : min (pairMeet X.history.original X.first) (pairMeet X.history.original X.second) =
      min q.val r := by
    rcases hi with ⟨ha,_,hb⟩ | ⟨ha,_,hb⟩
    · exact congrArg₂ min ha.1 hb
    · exact (congrArg₂ min hb ha.1).trans (min_comm _ _)
  have entry : mixedPrefixSharedEntryV1 X = min (mixedPrefixCrossMeetV1 X) (min q.val r) := by
    exact congrArg (min (mixedPrefixCrossMeetV1 X)) cmp
  refine ⟨i,hi,?_⟩
  by_cases h : min q.val r ≤ mixedPrefixCrossMeetV1 X
  · exact Or.inl ⟨h,entry.trans (min_eq_right h)⟩
  · have hlt : mixedPrefixCrossMeetV1 X < min q.val r := lt_of_not_ge h
    have ne : X.first.1 ≠ X.second.1 := by
      intro e
      have meet : mixedPrefixCrossMeetV1 X = 1 := by
        unfold mixedPrefixCrossMeetV1
        rw [← e, pairMeet_selfV1]
      have h1 : q.val ≤ (1 : Level) := q.val.property.2
      exact (not_lt_of_ge (le_trans (min_le_left _ _) h1)) (meet ▸ hlt)
    rcases singleForkPaidOrigin A u v (left_ne_zero_of_mul hc) (right_ne_zero_of_mul hc)
        (X.first.1, X.second.1) ne with hO | ⟨n',w',hR,_,_⟩
    · exact (ne_of_lt (hlt.trans_le (min_le_left _ _)) hO.1).elim
    · obtain ⟨j,hn,hw,hm⟩ := onRank (X.first.1, X.second.1) hR
      have hj : j ≠ i := by
        intro e
        rw [e] at hm
        exact (ne_of_lt (hlt.trans_le (min_le_right _ _))) hm
      exact Or.inr ⟨j,hj,by rw [hn,hw]; exact hR,hm,
        (entry.trans (min_eq_left hlt.le)).trans hm,hm ▸ hlt⟩

end SKUpper.Route
