module
public import SKUpper.Assemblies.III.RouteSingleForkSelectedBinding
public import SKUpper.Assemblies.III.RouteSingleForkRankVariation
import all SKUpper.Assemblies.III.RouteSingleForkRankVariation
public import SKUpper.Route.Marked.NativeScheduleExpansion
import all SKUpper.Assemblies.VI.ReservedReceiverShapeBudgetV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open Marked.NativeSchedule

open private legal_of_moveWeight_ne from SKUpper.Assemblies.VI.ReservedReceiverShapeBudgetV4
open private drawnOrigin_creation from SKUpper.Assemblies.III.RouteSingleForkRankVariation

def AddressSlot.creationNames {v : ℕ} (a : AddressSlot v) (n : ℕ) : List ℕ :=
  match a with
  | .structural _ => []
  | .free _ => [n]

def MoveSlot.creationNames {v k : ℕ} (s : MoveSlot v k) (n : ℕ) : List ℕ :=
  match s with
  | .oldPair _ => []
  | .oldFresh _ a | .same a => AddressSlot.creationNames a n
  | .separate a b => AddressSlot.creationNames a n ++ AddressSlot.creationNames b (n+1)
  | .branch a => AddressSlot.creationNames a n ++ [n+1]

private theorem MoveSlot.creationNames_sublist {v k : ℕ} (s : MoveSlot v k) (n : ℕ) :
    (s.creationNames n).Sublist [n,n+1] := by
  cases s with
  | oldPair _ => simp [MoveSlot.creationNames]
  | oldFresh _ a | same a | branch a => cases a <;> simp [MoveSlot.creationNames, AddressSlot.creationNames]
  | separate a b => cases a <;> cases b <;> simp [MoveSlot.creationNames, AddressSlot.creationNames]

private theorem MoveSlot.length_creationNames {v k : ℕ} (s : MoveSlot v k) (n : ℕ) :
    (s.creationNames n).length = s.rankShape.rankCount := by
  cases s with
  | oldPair _ => rfl
  | oldFresh _ a | same a | branch a => cases a <;> rfl
  | separate a b => cases a <;> cases b <;> rfl

private theorem MoveSlot.creationRoster_shapeParams {v k : ℕ} (s : MoveSlot v k) (n : ℕ)
    (w : Fin s.rankShape.rankCount → ℝ) :
    withinMoveCreationRoster n (s.sample (shapeParams s.rankShape w)) =
      List.zip (s.creationNames n) (List.ofFn w) := by
  cases s with
  | oldPair _ => rfl
  | oldFresh _ a | same a | branch a =>
    cases a <;> simp [MoveSlot.creationNames, AddressSlot.creationNames, withinMoveCreationRoster,
      addressCreationRoster, shapeParams, MoveSlot.rankShape, AddressSlot.rankShape,
      MoveSlot.sample, AddressSlot.sample, ReservedMoveShape.rankCount, ReservedAddressShape.rankCount,
      ReservedMoveShape.slotParams, ReservedAddressShape.slotParams, List.ofFn_succ]
  | separate a b =>
    cases a <;> cases b <;> simp [MoveSlot.creationNames, AddressSlot.creationNames, withinMoveCreationRoster,
      addressCreationRoster, shapeParams, MoveSlot.rankShape, AddressSlot.rankShape,
      MoveSlot.sample, AddressSlot.sample, ReservedMoveShape.rankCount, ReservedAddressShape.rankCount,
      ReservedMoveShape.slotParams, ReservedAddressShape.slotParams, List.ofFn_succ]

private theorem legalMove_iff_reserved (D : Trial) {k : ℕ} (H : HistoryTree k)
    (u : WithinMove H.vertices k) : legalMove D H.skeleton u ↔ ReservedMoveLegalV4 D H u := by
  cases u <;> rfl

private theorem nextMark_apply_of_legal {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (g : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (h : legalMove D H.skeleton u) : (u.apply A).after.nextMark = H.nextMark + 2 := by
  cases u with
  | oldPair i j e => exact (g.1 i j e).2.2.2.1
  | oldFresh i a =>
    obtain ⟨_, _, _, _, _, mark⟩ := g.2.1 i a h
    exact mark.1
  | separate a b =>
    obtain ⟨_, _, _, _, _, _, _, _, mark⟩ := g.2.2.1 a b h.1 h.2
    exact mark.1
  | same a =>
    obtain ⟨_, _, _, _, _, _, mark⟩ := g.2.2.2.1 a h
    exact mark.1
  | branch a w =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, mark⟩ := g.2.2.2.2.1 a w h.1 h.2.1 h.2.2
    exact mark.1

private theorem creationRoster_transferSlot {k : ℕ} {H : HistoryTree k} {A B : AddressedAppend H}
    (e : A = B) (s : MoveSlot B.after.vertices B.arity) (w : ℝ × ℝ) (n : ℕ) :
    withinMoveCreationRoster n ((Marked.NativeSchedule.RowIndex.transferSlot e s).sample w) =
      withinMoveCreationRoster n (s.sample w) := by
  cases e
  rfl

section NativeRows
variable {D : Trial} {choices : SourceChoices D}
  (J : Marked.NativeSchedule.RowIndex choices Marked.NativeSchedule.singleForkFamily)

def singleForkRowRankNames : List ℕ := J.left.creationNames 1 ++ J.right.creationNames 3

theorem singleForkRowRankNames_length : (singleForkRowRankNames J).length =
    J.shapeKey.1.rankCount + J.shapeKey.2.rankCount := by
  simp [singleForkRowRankNames,RowIndex.shapeKey,MoveSlot.length_creationNames]

def singleForkRowRankName (i : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)) : ℕ :=
  (singleForkRowRankNames J).get (Fin.cast (singleForkRowRankNames_length J).symm i)

private theorem singleForkRowRankNames_nodup : (singleForkRowRankNames J).Nodup := by
  have h := (MoveSlot.creationNames_sublist J.left 1).append
    (MoveSlot.creationNames_sublist J.right 3)
  exact (show ([1,2] ++ [3,4] : List ℕ).Nodup by decide).sublist h

theorem singleForkRowRankName_injective : Function.Injective (singleForkRowRankName J) := by
  intro i j h
  have eq := (singleForkRowRankNames_nodup J).injective_get h
  exact Fin.ext (congrArg (fun a : Fin (singleForkRowRankNames J).length => a.val) eq)

private theorem row_coefficient_ne (g : AllGeometry choices)
    (z : ((SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ))) (hz : z ∈ J.occupied) :
    (J.row g).coefficient z ≠ 0 := by
  let p := J.lift ⟨z,hz⟩
  have hs : p ∈ J.support := J.lift_support ⟨z,hz⟩
  have h := J.row_coefficient_flatten g p hs.1
  rw [J.flatten_lift ⟨z,hz⟩] at h
  exact h ▸ hs.2.2

private theorem row_firstGuard_on_occupied (x : SingleForkExterior) (w v : ℝ × ℝ)
    (hz : ((x,w),v) ∈ J.occupied) : J.firstGuard (x,w) := by
  let p := J.lift ⟨((x,w),v),hz⟩
  have hs : p ∈ J.support := J.lift_support ⟨((x,w),v),hz⟩
  have h : J.firstGuard (J.flatten p).1 := ⟨p.val.1.property,hs.1⟩
  rwa [J.flatten_lift ⟨((x,w),v),hz⟩] at h

private theorem row_creationRoster_explicit (g : AllGeometry choices)
    (x : SingleForkExterior) (w v : ℝ × ℝ) (hz : ((x,w),v) ∈ J.occupied) :
    let A := (singleForkScheduledChoice choices g x).val
    let u := (J.row g).firstMove x w
    let b := (J.row g).secondMove x w v
    singleForkAppendCreationRoster A u b =
      withinMoveCreationRoster 1 (J.left.sample w) ++ withinMoveCreationRoster 3 (J.right.sample v) := by
  let A := (singleForkScheduledChoice choices g x).val
  let u := (J.row g).firstMove x w
  let b := (J.row g).secondMove x w v
  have hc := row_coefficient_ne J g ((x,w),v) hz
  change u.coefficient D A.base.skeleton * b.coefficient D (u.apply A.first).after.skeleton ≠ 0 at hc
  have hu : legalMove D A.base.skeleton u := (legalMove_iff_reserved D A.base u).2
    (legal_of_moveWeight_ne A.base u (left_ne_zero_of_mul hc))
  have guard := row_firstGuard_on_occupied J x w v hz
  have h₀ : A.base.nextMark = 1 := singleFork_nextMark x
  have h₁ : (u.apply A.first).after.nextMark = 3 := by
    rw [nextMark_apply_of_legal A.firstGeometry u hu, h₀]
  change singleForkAppendCreationRoster A u b = _
  unfold singleForkAppendCreationRoster
  rw [h₀,h₁]
  apply congrArg (withinMoveCreationRoster 1 (J.left.sample w) ++ ·)
  change withinMoveCreationRoster 3 ((J.secondSlot g x w).sample v) = _
  rw [RowIndex.secondSlot, dite_eq_left guard]
  exact creationRoster_transferSlot (J.firstAppend_eq g ⟨(x,w),guard.1⟩ guard.2) J.right v 3

theorem singleForkScheduledCreationRoster (g : AllGeometry choices) (x : SingleForkExterior)
    (t : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ)
    (hz : shapePoint x J.shapeKey.1 J.shapeKey.2 t ∈ J.occupied) :
    let z := shapePoint x J.shapeKey.1 J.shapeKey.2 t
    let A := (singleForkScheduledChoice choices g x).val
    let u := (J.row g).firstMove x z.1.2
    let v := (J.row g).secondMove x z.1.2 z.2
    singleForkAppendCreationRoster A u v = List.zip (singleForkRowRankNames J) (List.ofFn t) := by
  obtain ⟨⟨w,v⟩, rfl⟩ := (reservedRankAppendV4 J.shapeKey.1.rankCount J.shapeKey.2.rankCount).surjective t
  generalize hpoint : shapePoint x J.shapeKey.1 J.shapeKey.2
    (reservedRankAppendV4 J.shapeKey.1.rankCount J.shapeKey.2.rankCount (w,v)) = z at hz ⊢
  rw [shapePoint_append] at hpoint
  subst z
  dsimp only
  have hL : withinMoveCreationRoster 1 (J.left.sample (shapeParams J.shapeKey.1 w)) =
      (J.left.creationNames 1).zip (List.ofFn w) := MoveSlot.creationRoster_shapeParams J.left 1 w
  have hR : withinMoveCreationRoster 3 (J.right.sample (shapeParams J.shapeKey.2 v)) =
      (J.right.creationNames 3).zip (List.ofFn v) := MoveSlot.creationRoster_shapeParams J.right 3 v
  rw [row_creationRoster_explicit J g x _ _ hz, hL, hR, reservedRankAppendV4_list, singleForkRowRankNames]
  exact (List.zip_append (by simp [MoveSlot.length_creationNames, RowIndex.shapeKey])).symm

theorem singleForkScheduledOriginAtRank (g : AllGeometry choices) (x : SingleForkExterior)
    (t : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) → ℝ)
    (hz : shapePoint x J.shapeKey.1 J.shapeKey.2 t ∈ J.occupied) :
    let z := shapePoint x J.shapeKey.1 J.shapeKey.2 t
    let A := (singleForkScheduledChoice choices g x).val
    let u := (J.row g).firstMove x z.1.2
    let v := (J.row g).secondMove x z.1.2 z.2
    let X := A.summand u v
    ∀ (ab : Fin X.arity × Fin X.arity) {n : ℕ} {w : ℝ}, X.history.testedOrigin ab = .drawn n w →
      ∃ i, singleForkRowRankName J i = n ∧ t i = w ∧
        pairMeet X.history.original ab = freeQuantile D (t i) := by
  intro z A u v X ab n w horigin
  have hCoeff := row_coefficient_ne J g z hz
  have hc : u.coefficient D A.base.skeleton * v.coefficient D (u.apply A.first).after.skeleton ≠ 0 := hCoeff
  have hu : legalMove D A.base.skeleton u := (legalMove_iff_reserved D A.base u).2
    (legal_of_moveWeight_ne A.base u (left_ne_zero_of_mul hc))
  have hv : legalMove D (u.apply A.first).after.skeleton v := (legalMove_iff_reserved D _ v).2
    (legal_of_moveWeight_ne _ v (right_ne_zero_of_mul hc))
  obtain ⟨hIn,hMeet⟩ := drawnOrigin_creation A
    (singleForkBase_marks_unpaid (singleForkScheduledChoice choices g x)) u v hu hv ab horigin
  have hRoster := singleForkScheduledCreationRoster J g x t hz
  change singleForkAppendCreationRoster A u v = _ at hRoster
  rw [hRoster] at hIn
  obtain ⟨idx, hIndex⟩ := List.get_of_mem hIn
  have hi : idx.val < J.shapeKey.1.rankCount + J.shapeKey.2.rankCount := by
    have h := idx.isLt
    simpa only [List.length_zip, singleForkRowRankNames_length, List.length_ofFn, min_self] using h
  let i : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount) := ⟨idx.val,hi⟩
  have hlookup : ((singleForkRowRankNames J).zip (List.ofFn t))[idx.val]? = some (n,w) := by
    rw [List.getElem?_eq_getElem idx.isLt]
    exact congrArg some hIndex
  obtain ⟨hName,hRank⟩ := List.getElem?_zip_eq_some.1 hlookup
  have hNameIdx : idx.val < (singleForkRowRankNames J).length := by rwa [singleForkRowRankNames_length]
  rw [List.getElem?_eq_getElem hNameIdx] at hName
  have hRankIdx : idx.val < (List.ofFn t).length := by simpa only [List.length_ofFn] using hi
  rw [List.getElem?_eq_getElem hRankIdx, List.getElem_ofFn] at hRank
  have hn : singleForkRowRankName J i = n := Option.some.inj hName
  have hw : t i = w := Option.some.inj hRank
  exact ⟨i,hn,hw,by rw [hw]; exact hMeet⟩

end NativeRows

end SKUpper.Route
