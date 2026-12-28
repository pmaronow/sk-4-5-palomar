module
public import SKUpper.Assemblies.VI.MixedPrefixClockGeometryV1
import all SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
import all SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace SKUpper.Route

open Marked.NativeSchedule
open private joinedAppend chartFirst chartSecond
  from SKUpper.Assemblies.III.RouteSingleForkScheduledReadout
open private originCode transportHistory_originCode
  from SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6

private def prefixClockPattern {H : HistoryTree 2} (X : ConnectedSummand H) :
    TestedOrigin × TestedOrigin × TestedOrigin × Prop :=
  (originCode (X.history.testedOrigin X.first),
    originCode (X.history.testedOrigin X.second),
    originCode (X.history.testedOrigin (X.first.1,X.second.1)),
    mixedPrefixCrossMeetV1 X <
      min (pairMeet X.history.original X.first) (pairMeet X.history.original X.second))

private theorem prefixClockPattern_of_heq {H : HistoryTree 2}
    {A A' : AddressedAppend H} {B : AddressedAppend A.after} {B' : AddressedAppend A'.after}
    (h₁ : A = A') (h₂ : HEq B B') :
    prefixClockPattern (joinedAppend A B) = prefixClockPattern (joinedAppend A' B') := by
  cases h₁
  cases eq_of_heq h₂
  rfl

variable {D : Trial} {choices : SourceChoices D}
  (g : AllGeometry choices) (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

private abbrev firstPair := chartFirst J
private abbrev secondPair := chartSecond J
private abbrev crossPair := ((firstPair J).1, (secondPair J).1)

private def templatePrefixClockPattern :
    TestedOrigin × TestedOrigin × TestedOrigin × Prop :=
  let H := J.secondCell.template.after
  (originCode (H.testedOrigin (firstPair J)),
    originCode (H.testedOrigin (secondPair J)),
    originCode (H.testedOrigin (crossPair J)),
    pairMeet H.original (crossPair J) <
      min (pairMeet H.original (firstPair J)) (pairMeet H.original (secondPair J)))

private theorem prefixClockPattern_on_chart (z : J.occupied) :
    let A := (singleForkScheduledChoice choices g z.val.1.1).val
    let u := (J.row g).firstMove z.val.1.1 z.val.1.2
    let v := (J.row g).secondMove z.val.1.1 z.val.1.2 z.val.2
    prefixClockPattern (A.summand u v) = templatePrefixClockPattern J := by
  let p := J.lift z
  have hz := J.flatten_lift z
  have hs := J.lift_support z
  let A (y : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    (singleForkScheduledChoice choices g y.1.1).val
  let a (y : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) := (J.row g).firstMove y.1.1 y.1.2
  let b (y : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) := (J.row g).secondMove y.1.1 y.1.2 y.2
  let shape (y : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    prefixClockPattern ((A y).summand (a y) (b y))
  change shape z.val = templatePrefixClockPattern J
  rw [← hz]
  calc
    _ = prefixClockPattern (joinedAppend (J.firstCell.append p.val.1) (J.secondCell.append p)) :=
      prefixClockPattern_of_heq (J.row_firstAppend_flatten g p hs.1)
        (J.row_secondAppend_flatten g p hs.1 hs.2.1)
    _ = _ := by
      let H := J.secondCell.template.after
      let e := J.secondCell.relevel p
      let rank := J.secondCell.output.ranks p
      refine Prod.ext (transportHistory_originCode H e rank _) (Prod.ext
        (transportHistory_originCode H e rank _) (Prod.ext
        (transportHistory_originCode H e rank _) ?_))
      apply propext
      change e (pairMeet H.original (crossPair J)) <
        min (e (pairMeet H.original (firstPair J))) (e (pairMeet H.original (secondPair J))) ↔ _
      simp only [templatePrefixClockPattern, lt_min_iff, OrderIso.lt_iff_lt]
      rfl

private theorem fixedClockPattern_at
    (q : SingleForkExterior) (t : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ)
    (hz : shapePoint q J.shapeKey.1 J.shapeKey.2 t ∈ J.occupied) :
    prefixClockPattern (mixedPrefixScheduledSummandV1 g J q t) = templatePrefixClockPattern J :=
  prefixClockPattern_on_chart g J ⟨_,hz⟩

private theorem drawnCode_eq_iff {a b : TestedOrigin} (ha : isDrawn a = true)
    (h : originCode a = originCode b) : isDrawn b = true := by
  cases a <;> cases b <;> simp_all [isDrawn,originCode]

private theorem drawnCode_name {i j : ℕ} {a b : ℝ}
    (h : originCode (.drawn i a) = originCode (.drawn j b)) : i = j := by
  exact (TestedOrigin.drawn.inj h).1

private theorem original_not_drawn {k : ℕ} {H : HistoryTree k} {ab : Fin k × Fin k}
    {q : Level} (h : atOriginalTag H ab q) :
    isDrawn (H.testedOrigin ab) = false := by
  rcases h.2 with h | h <;> rw [h] <;> rfl

def mixedPrefixClockOrderV1 {H : HistoryTree 2} (X : ConnectedSummand H) (q : Level)
    (originalFirst : Bool) (paidName : ℕ) (paidRank : ℝ) (paidLevel : Level) : Prop :=
  if originalFirst then
    atOriginalTag X.history X.first q ∧
      X.history.testedOrigin X.second = .drawn paidName paidRank ∧
      pairMeet X.history.original X.second = paidLevel
  else
    atOriginalTag X.history X.second q ∧
      X.history.testedOrigin X.first = .drawn paidName paidRank ∧
      pairMeet X.history.original X.first = paidLevel

def mixedPrefixContactClockV1 {H : HistoryTree 2} (X : ConnectedSummand H) (q r : Level)
    (earlier : Option (ℕ × ℝ × Level)) : Prop :=
  match earlier with
  | none => min q r ≤ mixedPrefixCrossMeetV1 X ∧ mixedPrefixSharedEntryV1 X = min q r
  | some (n,w,b) =>
      X.history.testedOrigin (X.first.1, X.second.1) = .drawn n w ∧
      mixedPrefixCrossMeetV1 X = b ∧ mixedPrefixSharedEntryV1 X = b ∧ b < min q r

abbrev MixedPrefixRankSlotV1 := Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)

def mixedPrefixOccupiedUnmaskedV1
    (q : SingleForkExterior) (t : MixedPrefixRankSlotV1 J → ℝ) : Prop :=
  let X := mixedPrefixScheduledSummandV1 g J q t
  shapePoint q J.shapeKey.1 J.shapeKey.2 t ∈ J.occupied ∧
    ¬ (singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q.val X)

def mixedPrefixFixedClockGeometryV1 (originalFirst : Bool) (i : MixedPrefixRankSlotV1 J) (earlier : Option (MixedPrefixRankSlotV1 J))
    (q : SingleForkExterior) (t : MixedPrefixRankSlotV1 J → ℝ) : Prop :=
  let X := mixedPrefixScheduledSummandV1 g J q t
  mixedPrefixClockOrderV1 X q.val originalFirst (singleForkRowRankName J i) (t i)
    (freeQuantile D (t i)) ∧
  mixedPrefixContactClockV1 X q.val (freeQuantile D (t i))
    (earlier.map (fun j => (singleForkRowRankName J j, t j, freeQuantile D (t j))))

private theorem fixedOrder_transfer (q q' : SingleForkExterior)
    (t t' : MixedPrefixRankSlotV1 J → ℝ) (i i' : MixedPrefixRankSlotV1 J) (b b' : Bool)
    (hc : prefixClockPattern (mixedPrefixScheduledSummandV1 g J q t) =
      prefixClockPattern (mixedPrefixScheduledSummandV1 g J q' t'))
    (h : mixedPrefixClockOrderV1 (mixedPrefixScheduledSummandV1 g J q t) q.val b
      (singleForkRowRankName J i) (t i) (freeQuantile D (t i)))
    (h' : mixedPrefixClockOrderV1 (mixedPrefixScheduledSummandV1 g J q' t') q'.val b'
      (singleForkRowRankName J i') (t' i') (freeQuantile D (t' i'))) :
    b = b' ∧ i = i' := by
  let X := mixedPrefixScheduledSummandV1 g J q t
  let Y := mixedPrefixScheduledSummandV1 g J q' t'
  have c₁ : originCode (X.history.testedOrigin X.first) = originCode (Y.history.testedOrigin Y.first) :=
    congrArg Prod.fst hc
  have c₂ : originCode (X.history.testedOrigin X.second) = originCode (Y.history.testedOrigin Y.second) :=
    congrArg (fun z => z.2.1) hc
  cases b <;> cases b'
  · change atOriginalTag X.history X.second q.val ∧ _ ∧ _ at h
    change atOriginalTag Y.history Y.second q'.val ∧ _ ∧ _ at h'
    rw [h.2.1,h'.2.1] at c₁
    exact ⟨rfl,singleForkRowRankName_injective J (drawnCode_name c₁)⟩
  · change atOriginalTag X.history X.second q.val ∧ _ ∧ _ at h
    change atOriginalTag Y.history Y.first q'.val ∧ _ ∧ _ at h'
    have hd : isDrawn (X.history.testedOrigin X.first) = true := by rw [h.2.1]; rfl
    exact Bool.false_ne_true ((original_not_drawn h'.1).symm.trans (drawnCode_eq_iff hd c₁)) |>.elim
  · change atOriginalTag X.history X.first q.val ∧ _ ∧ _ at h
    change atOriginalTag Y.history Y.second q'.val ∧ _ ∧ _ at h'
    have hd : isDrawn (Y.history.testedOrigin Y.first) = true := by rw [h'.2.1]; rfl
    exact Bool.false_ne_true ((original_not_drawn h.1).symm.trans (drawnCode_eq_iff hd c₁.symm)) |>.elim
  · change atOriginalTag X.history X.first q.val ∧ _ ∧ _ at h
    change atOriginalTag Y.history Y.first q'.val ∧ _ ∧ _ at h'
    rw [h.2.1,h'.2.1] at c₂
    exact ⟨rfl,singleForkRowRankName_injective J (drawnCode_name c₂)⟩

private theorem min_testedLevels {H : HistoryTree 2} {X : ConnectedSummand H}
    {q r : Level} {b : Bool} {n : ℕ} {w : ℝ} (h : mixedPrefixClockOrderV1 X q b n w r) :
    min (pairMeet X.history.original X.first) (pairMeet X.history.original X.second) = min q r := by
  cases b
  · change atOriginalTag X.history X.second q ∧ _ ∧ _ at h
    exact (congrArg₂ min h.2.2 h.1.1).trans (min_comm _ _)
  · change atOriginalTag X.history X.first q ∧ _ ∧ _ at h
    exact congrArg₂ min h.1.1 h.2.2

private theorem fixedGeometry_at (q : SingleForkExterior) (t : MixedPrefixRankSlotV1 J → ℝ)
    (live : mixedPrefixOccupiedUnmaskedV1 g J q t) :
    ∃ (b : Bool) (i : MixedPrefixRankSlotV1 J) (j : Option (MixedPrefixRankSlotV1 J)), (∀ k ∈ j, k ≠ i) ∧ mixedPrefixFixedClockGeometryV1 g J b i j q t := by
  have geom := mixedPrefixOccupiedClockGeometryV1 g J q t live.1 live.2
  obtain ⟨i,order,meet⟩ := geom
  have b : ∃ b : Bool, mixedPrefixClockOrderV1 (mixedPrefixScheduledSummandV1 g J q t) q.val b
      (singleForkRowRankName J i) (t i) (freeQuantile D (t i)) := by
    exact order.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  obtain ⟨b,hb⟩ := b
  rcases meet with h | ⟨j,ne,h₁,h₂,h₃,h₄⟩
  · exact ⟨b,i,none,by simp,⟨hb,h⟩⟩
  · refine ⟨b,i,some j,?_ ,⟨hb,h₁,h₂,h₃,h₄⟩⟩
    simpa using ne

private theorem fixedGeometry_eq (q q' : SingleForkExterior)
    (t t' : MixedPrefixRankSlotV1 J → ℝ) (i i' : MixedPrefixRankSlotV1 J) (b b' : Bool)
    (j j' : Option (MixedPrefixRankSlotV1 J))
    (hc : prefixClockPattern (mixedPrefixScheduledSummandV1 g J q t) =
      prefixClockPattern (mixedPrefixScheduledSummandV1 g J q' t'))
    (h : mixedPrefixFixedClockGeometryV1 g J b i j q t)
    (h' : mixedPrefixFixedClockGeometryV1 g J b' i' j' q' t') :
    b = b' ∧ i = i' ∧ j = j' := by
  obtain ⟨eb,ei⟩ := fixedOrder_transfer g J q q' t t' i i' b b' hc h.1 h'.1
  refine ⟨eb,ei,?_⟩
  let X := mixedPrefixScheduledSummandV1 g J q t
  let Y := mixedPrefixScheduledSummandV1 g J q' t'
  have c₃ : originCode (X.history.testedOrigin (X.first.1,X.second.1)) =
      originCode (Y.history.testedOrigin (Y.first.1,Y.second.1)) :=
    congrArg (fun z => z.2.2.1) hc
  have cmp : (mixedPrefixCrossMeetV1 X < min q.val (freeQuantile D (t i))) =
      (mixedPrefixCrossMeetV1 Y < min q'.val (freeQuantile D (t' i'))) := by
    have e := congrArg (fun z => z.2.2.2) hc
    change (mixedPrefixCrossMeetV1 X < min (pairMeet X.history.original X.first)
      (pairMeet X.history.original X.second)) =
      (mixedPrefixCrossMeetV1 Y < min (pairMeet Y.history.original Y.first)
      (pairMeet Y.history.original Y.second)) at e
    rwa [min_testedLevels h.1, min_testedLevels h'.1] at e
  have h := h.2
  have h' := h'.2
  cases j with
  | none =>
    cases j' with
    | none => rfl
    | some j' =>
      change min q.val (freeQuantile D (t i)) ≤ mixedPrefixCrossMeetV1 X ∧ _ at h
      change Y.history.testedOrigin _ = _ ∧ mixedPrefixCrossMeetV1 Y = _ ∧ _ ∧ _ at h'
      exact ((not_lt_of_ge h.1) (cmp.symm.mp (h'.2.1.symm ▸ h'.2.2.2))).elim
  | some j =>
    cases j' with
    | none =>
      change X.history.testedOrigin _ = _ ∧ mixedPrefixCrossMeetV1 X = _ ∧ _ ∧ _ at h
      change min q'.val (freeQuantile D (t' i')) ≤ mixedPrefixCrossMeetV1 Y ∧ _ at h'
      exact ((not_lt_of_ge h'.1) (cmp.mp (h.2.1.symm ▸ h.2.2.2))).elim
    | some j' =>
      change X.history.testedOrigin _ = .drawn (singleForkRowRankName J j) (t j) ∧ _ at h
      change Y.history.testedOrigin _ = .drawn (singleForkRowRankName J j') (t' j') ∧ _ at h'
      rw [h.1,h'.1] at c₃
      exact congrArg some (singleForkRowRankName_injective J (drawnCode_name c₃))

theorem mixedPrefixNativeFixedClockGeometryV1 :
    (∀ q t, ¬ mixedPrefixOccupiedUnmaskedV1 g J q t) ∨
    ∃ (originalFirst : Bool) (i : MixedPrefixRankSlotV1 J) (earlier : Option (MixedPrefixRankSlotV1 J)),
      (∀ j ∈ earlier, j ≠ i) ∧ ∀ q t, mixedPrefixOccupiedUnmaskedV1 g J q t →
        mixedPrefixFixedClockGeometryV1 g J originalFirst i earlier q t := by
  by_cases empty : ∀ q t, ¬ mixedPrefixOccupiedUnmaskedV1 g J q t
  · exact Or.inl empty
  · push Not at empty
    obtain ⟨q,t,h⟩ := empty
    obtain ⟨b,i,j,ne,geo⟩ := fixedGeometry_at g J q t h
    refine Or.inr ⟨b,i,j,ne,?_⟩
    intro q' t' h'
    obtain ⟨b',i',j',_,geo'⟩ := fixedGeometry_at g J q' t' h'
    have equiv := (fixedClockPattern_at g J q t h.1).trans (fixedClockPattern_at g J q' t' h'.1).symm
    obtain ⟨rfl,rfl,rfl⟩ := fixedGeometry_eq g J q q' t t' i i' b b' j j' equiv geo geo'
    exact geo'

end SKUpper.Route
