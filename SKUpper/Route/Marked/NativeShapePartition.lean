module
public import SKUpper.Marked.NativeScheduledRowSelect
public import SKUpper.Route.Marked.NativeSlotMeasures
public import SKUpper.Definitions.Local.III.SignedSummands

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators

namespace SKUpper.Marked.NativeSchedule

open SKUpper.Route (MoveSlot ScheduledMoveRows)

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def connectedAt {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (g : AllGeometry choices) (F : HistoryFamily I k) (x : I) :
    ConnectedAppends D k where
  base := (pipeline choices g F).base x
  first := (pipeline choices g F).first x
  firstGeometry := (pipeline choices g F).firstGeometry x
  second := (pipeline choices g F).second x
  secondGeometry := (pipeline choices g F).secondGeometry x

theorem rankShape_injective {v k : ℕ} : Function.Injective (@MoveSlot.rankShape v k) := by
  intro l r h
  have he : indexOfSlot l = indexOfSlot r := reservedMoveShapeV4_injective (by
    simpa only [indexOfSlot_rankShape] using h)
  exact Option.some.inj (by rw [← slotOfIndex_indexOfSlot l, ← slotOfIndex_indexOfSlot r, he])

theorem ofMove_rankShape {v k : ℕ} (u : WithinMove v k) :
    (MoveSlot.ofMove u).rankShape = ReservedMoveShape.ofNative u := by
  cases u with
  | oldPair _ _ _ => rfl
  | oldFresh _ a | same a | branch a _ => rcases a with i | ⟨i,w⟩ <;> rfl
  | separate a b => rcases a with i | ⟨i,w⟩ <;> rcases b with j | ⟨j,z⟩ <;> rfl

theorem read_slotShape {v k : ℕ} (s : MoveSlot v k) {a : ReservedMoveShape}
    (h : s.rankShape = a) (xs : List ℝ) (hlen : a.rankCount ≤ xs.length) :
    a.read xs = some (s.sample (a.slotParams xs)) := by
  subst a
  exact s.read_shape xs hlen

theorem exists_slot_of_read {v k : ℕ} {a : ReservedMoveShape} {xs : List ℝ} {u : WithinMove v k}
    (h : a.read xs = some u) (hlen : a.rankCount ≤ xs.length) :
    ∃ s : MoveSlot v k, s.rankShape = a ∧ s.sample (a.slotParams xs) = u := by
  let s := MoveSlot.ofMove u
  have hs : s.rankShape = a := (ofMove_rankShape u).trans (ReservedMoveShape.ofNative_of_read h)
  exact ⟨s, hs, Option.some.inj ((read_slotShape s hs xs hlen).symm.trans h)⟩

theorem transferSlot_rankShape {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H}
    (e : A = B) (s : MoveSlot B.after.vertices B.arity) :
    (RowIndex.transferSlot e s).rankShape = s.rankShape := by
  cases e
  rfl

namespace RowIndex

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} {F : HistoryFamily I k} (J : RowIndex choices F)

def shapeKey : ReservedMoveShape × ReservedMoveShape := (J.left.rankShape,J.right.rankShape)

theorem secondSlot_rankShape (g : AllGeometry choices) (p : J.firstFiber)
    (h₁ : J.left.canonical p.val.2 = p.val.2) :
    (J.secondSlot g p.val.1 p.val.2).rankShape = J.right.rankShape := by
  have h : J.firstGuard p.val := ⟨p.property, h₁⟩
  rw [secondSlot, dite_eq_left h]
  apply transferSlot_rankShape

theorem eq_of_occupied_shapes (K : RowIndex choices F) (z : (I × (ℝ × ℝ)) × (ℝ × ℝ))
    (hJ : z ∈ J.occupied) (hK : z ∈ K.occupied) (hKey : J.shapeKey = K.shapeKey) : J = K := by
  obtain ⟨p, _, hp⟩ := hJ
  obtain ⟨q, _, hq⟩ := hK
  have h : J.flatten p = K.flatten q := hp.trans hq.symm
  have h₁ : p.val.1.val = q.val.1.val := congrArg Prod.fst h
  have h₂ : p.val.2 = q.val.2 := congrArg Prod.snd h
  rcases J with ⟨l,c,r,a⟩
  rcases K with ⟨l',c',r',a'⟩
  have hl : l = l' := rankShape_injective (congrArg Prod.fst hKey)
  subst l'
  have hc : c = c' := Subtype.ext (p.val.1.property.symm.trans ((congrArg (l.pattern D F) h₁).trans q.val.1.property))
  subst c'
  have hr : r = r' := rankShape_injective (congrArg Prod.snd hKey)
  subst r'
  have he : p.val.1 = q.val.1 := Subtype.ext h₁
  have ha : a = a' := Subtype.ext (p.property.symm.trans
    ((congrArg (r.pattern D (cellOf choices c).output) (Prod.ext he h₂)).trans q.property))
  subst a'
  rfl

def payoff (g : AllGeometry choices) (f : ScheduledMoveRows.Readout (pipeline choices g F))
    (z : (I × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ :=
  (J.row g).occupied.indicator (fun z => (J.row g).coefficient z *
    f z.1.1 ((J.row g).firstMove z.1.1 z.1.2) ((J.row g).secondMove z.1.1 z.1.2 z.2)) z

end RowIndex

variable {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
  {choices : SourceChoices D} (g : AllGeometry choices) (F : HistoryFamily I k)
  (f : ScheduledMoveRows.Readout (pipeline choices g F))

def shapePoint (x : I) (a b : ReservedMoveShape) (w : Fin (a.rankCount + b.rankCount) → ℝ) :
    (I × (ℝ × ℝ)) × (ℝ × ℝ) :=
  ((x,a.slotParams (List.ofFn w)),b.slotParams ((List.ofFn w).drop a.rankCount))

theorem shapeChart_eq_row_of_mem (x : I) (a b : ReservedMoveShape) (w : Fin (a.rankCount + b.rankCount) → ℝ)
    (J : RowIndex choices F) (hKey : J.shapeKey = (a,b)) (hmem : shapePoint x a b w ∈ J.occupied) :
    reservedConnectedRankChartV4 (connectedAt choices g F x) (f x) a b w =
      J.payoff g f (shapePoint x a b w) := by
  let ys := List.ofFn w
  let p := shapePoint x a b w
  have hl : J.left.rankShape = a := congrArg Prod.fst hKey
  have h₁ : a.rankCount ≤ ys.length := by simp [ys]
  have h₂ : b.rankCount ≤ (ys.drop a.rankCount).length := by simp [ys]
  have hImage := hmem
  obtain ⟨r, hr, he⟩ := hImage
  have hp : r.val.1.val = p.1 := congrArg Prod.fst he
  have ht := J.secondSlot_rankShape g r.val.1 hr.1
  have hs : (J.secondSlot g p.1.1 p.1.2).rankShape = b := by
    change (J.secondSlot g r.val.1.val.1 r.val.1.val.2).rankShape = _ at ht
    rw [hp] at ht
    exact ht.trans (congrArg Prod.snd hKey)
  let A := connectedAt choices g F x
  let test : (u : A.FirstChoice) → A.SecondChoice u → ℝ := f x
  let left : MoveSlot A.base.vertices k := J.left
  have hleft : left.rankShape = a := hl
  change reservedConnectedRankChartV4 A test a b w = _
  unfold reservedConnectedRankChartV4
  dsimp only
  have hread : a.read (v := A.base.vertices) (k := k) (List.ofFn w) =
      some (left.sample (a.slotParams ys)) := read_slotShape left hleft ys h₁
  rw [hread]
  dsimp only
  let u := left.sample (a.slotParams ys)
  let U := u.apply A.first
  let right : MoveSlot U.after.vertices U.arity := J.secondSlot g p.1.1 p.1.2
  have hright : right.rankShape = b := hs
  have hread₂ : b.read (v := U.after.vertices) (k := U.arity) ((List.ofFn w).drop a.rankCount) =
      some (right.sample (b.slotParams (ys.drop a.rankCount))) :=
    read_slotShape right hright (ys.drop a.rankCount) h₂
  rw [hread₂]
  dsimp only
  have hRow : shapePoint x a b w ∈ (J.row g).occupied := hmem
  rw [RowIndex.payoff, Set.indicator_of_mem hRow]
  unfold Route.ScheduledRowCell.coefficient
  exact (mul_assoc _ _ _).symm

theorem exists_occupied_of_chart_nonzero (x : I) (a b : ReservedMoveShape)
    (w : Fin (a.rankCount + b.rankCount) → ℝ)
    (h : reservedConnectedRankChartV4 (connectedAt choices g F x) (f x) a b w ≠ 0) :
    ∃ J : RowIndex choices F, J.shapeKey = (a,b) ∧ shapePoint x a b w ∈ J.occupied := by
  let ys := List.ofFn w
  have h₁ : a.rankCount ≤ ys.length := by simp [ys]
  have h₂ : b.rankCount ≤ (ys.drop a.rankCount).length := by simp [ys]
  let A := connectedAt choices g F x
  have original := h
  unfold reservedConnectedRankChartV4 at h
  cases ha : a.read (v := A.base.vertices) (k := k) ys with
  | none => simp [ys,ha] at h
  | some u =>
    obtain ⟨l, hl, hu⟩ := exists_slot_of_read ha h₁
    subst u
    let w₁ := a.slotParams ys
    let w₂ := b.slotParams (ys.drop a.rankCount)
    let U := sampledFirst g F l x w₁
    cases hb : b.read (v := U.after.vertices) (k := U.arity) (ys.drop a.rankCount) with
    | none => simp [ys, w₁, U, A, ha, hb] at h
    | some v =>
      obtain ⟨s, hs, hv⟩ := exists_slot_of_read hb h₂
      subst v
      have hc₁ : l.canonical w₁ = w₁ := by
        simpa only [w₁, hl] using canonical_shapeParams l ys
      have hc₂ : s.canonical w₂ = w₂ := by
        simpa only [w₂, hs] using canonical_shapeParams s (ys.drop a.rankCount)
      have hweight : ((l.sample w₁).coefficient D (F.history x).skeleton *
          (s.sample w₂).coefficient D U.after.skeleton) ≠ 0 := by
        intro eq
        have hz : reservedConnectedRankChartV4 A (f x) a b w = 0 := by
          let test : (u : A.FirstChoice) → A.SecondChoice u → ℝ := f x
          change reservedConnectedRankChartV4 A test a b w = 0
          unfold reservedConnectedRankChartV4
          dsimp only
          have hread : a.read (v := A.base.vertices) (k := k) (List.ofFn w) = some (l.sample w₁) := ha
          rw [hread]
          dsimp only
          let X := (l.sample w₁).apply A.first
          have hsecond : b.read (v := X.after.vertices) (k := X.arity) ((List.ofFn w).drop a.rankCount) =
              some (s.sample w₂) := hb
          rw [hsecond]
          dsimp only
          change (l.sample w₁).coefficient D (F.history x).skeleton *
            ((s.sample w₂).coefficient D U.after.skeleton * _) = 0
          rw [← mul_assoc, eq, zero_mul]
        exact original hz
      let J := rowAt g F l x w₁ hc₁ s w₂
      refine ⟨J, Prod.ext hl ((transferSlot_rankShape (sampledFirst_eq g F l x w₁ hc₁).symm s).trans hs), ?_⟩
      exact rowAt_occupied g F l x w₁ hc₁ s w₂ hc₂ hweight

theorem shapeChart_eq_sum (x : I) (a b : ReservedMoveShape) (w : Fin (a.rankCount + b.rankCount) → ℝ) :
    let _ := Fintype.ofFinite (RowIndex choices F)
    reservedConnectedRankChartV4 (connectedAt choices g F x) (f x) a b w =
      ∑ J : RowIndex choices F, if J.shapeKey = (a,b) then J.payoff g f (shapePoint x a b w) else 0 := by
  let _ := Fintype.ofFinite (RowIndex choices F)
  let p := shapePoint x a b w
  change reservedConnectedRankChartV4 (connectedAt choices g F x) (f x) a b w =
    ∑ J : RowIndex choices F, if J.shapeKey = (a,b) then J.payoff g f p else 0
  by_cases h : ∃ J : RowIndex choices F, J.shapeKey = (a,b) ∧ p ∈ J.occupied
  · obtain ⟨J, hkey, hmem⟩ := h
    rw [shapeChart_eq_row_of_mem g F f x a b w J hkey hmem]
    have hsum : (∑ K : RowIndex choices F,
        if K.shapeKey = (a,b) then K.payoff g f p else 0) = J.payoff g f p := by
      rw [Finset.sum_eq_single_of_mem J (Finset.mem_univ J)]
      · rw [ite_eq_left hkey]
      · intro K _ hK
        by_cases hk : K.shapeKey = (a,b)
        · have hn : p ∉ K.occupied := fun hp => hK (K.eq_of_occupied_shapes J p hp hmem (hk.trans hkey.symm))
          simp [hk, RowIndex.payoff, RowIndex.row, hn]
        · simp [hk]
    exact hsum.symm
  · have hz : reservedConnectedRankChartV4 (connectedAt choices g F x) (f x) a b w = 0 :=
      not_ne_iff.mp (fun hn => h (exists_occupied_of_chart_nonzero g F f x a b w hn))
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro K _
    by_cases hk : K.shapeKey = (a,b)
    · have hn : p ∉ K.occupied := fun hp => h ⟨K,hk,hp⟩
      simp [hk, RowIndex.payoff, RowIndex.row, hn]
    · simp [hk]

end SKUpper.Marked.NativeSchedule
