module
public import SKUpper.Route.Marked.NativeRankCoordinates
public import SKUpper.Assemblies.VI.ReservedConnectedRankSumV4

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon
open scoped Classical

namespace SKUpper.Marked.NativeSchedule

open SKUpper.Route (AddressSlot MoveSlot)

def _root_.SKUpper.Route.AddressSlot.rankShape {v : ℕ} : AddressSlot v → ReservedAddressShape
  | .structural i => .structural i.val
  | .free i => .free i.val

def _root_.SKUpper.Route.MoveSlot.rankShape {v k : ℕ} : MoveSlot v k → ReservedMoveShape
  | .oldPair ij => .oldPair ij.val.1.val ij.val.2.val
  | .oldFresh i a => .oldFresh i.val a.rankShape
  | .separate a b => .separate a.rankShape b.rankShape
  | .same a => .same a.rankShape
  | .branch a => .branch a.rankShape

def _root_.SKUpper.ReservedAddressShape.slotParams (a : ReservedAddressShape) (ranks : List ℝ) : ℝ :=
  match a with
  | .structural _ => 0
  | .free _ => ranks.head?.getD 0

def _root_.SKUpper.ReservedMoveShape.slotParams (s : ReservedMoveShape) (ranks : List ℝ) : ℝ × ℝ :=
  match s with
  | .oldPair .. => (0,0)
  | .oldFresh _ a | .same a => (a.slotParams ranks,0)
  | .separate a b => (a.slotParams ranks,b.slotParams (ranks.drop a.rankCount))
  | .branch a => (a.slotParams ranks,(ranks.drop a.rankCount).head?.getD 0)

theorem _root_.SKUpper.Route.AddressSlot.read_shape {v : ℕ} (a : AddressSlot v) (xs : List ℝ)
    (h : a.rankShape.rankCount ≤ xs.length) :
    a.rankShape.read xs = some (a.sample (a.rankShape.slotParams xs)) := by
  cases a with
  | structural i => simp [AddressSlot.rankShape,AddressSlot.sample,ReservedAddressShape.read,i.isLt]
  | free i =>
    cases xs with
    | nil => simp [AddressSlot.rankShape,ReservedAddressShape.rankCount] at h
    | cons w xs =>
      simp [AddressSlot.rankShape,AddressSlot.sample,ReservedAddressShape.read,ReservedAddressShape.slotParams,i.isLt]

theorem _root_.SKUpper.Route.MoveSlot.read_shape {v k : ℕ} (s : MoveSlot v k) (xs : List ℝ)
    (h : s.rankShape.rankCount ≤ xs.length) :
    s.rankShape.read xs = some (s.sample (s.rankShape.slotParams xs)) := by
  cases s with
  | oldPair ij =>
    simp [MoveSlot.rankShape,ReservedMoveShape.read,MoveSlot.sample,
      ij.val.1.isLt,ij.val.2.isLt,ij.property]
  | oldFresh i a =>
    have ha : a.rankShape.rankCount ≤ xs.length := h
    simp [MoveSlot.rankShape,ReservedMoveShape.read,MoveSlot.sample,
      ReservedMoveShape.slotParams,i.isLt,a.read_shape xs ha]
  | separate a b =>
    have h' : a.rankShape.rankCount + b.rankShape.rankCount ≤ xs.length := h
    have ha : a.rankShape.rankCount ≤ xs.length := by omega
    have hb : b.rankShape.rankCount ≤ (xs.drop a.rankShape.rankCount).length := by
      rw [List.length_drop]
      omega
    simp [MoveSlot.rankShape,ReservedMoveShape.read,MoveSlot.sample,ReservedMoveShape.slotParams,
      a.read_shape xs ha,b.read_shape _ hb]
  | same a =>
    have ha : a.rankShape.rankCount ≤ xs.length := h
    simp [MoveSlot.rankShape,ReservedMoveShape.read,MoveSlot.sample,
      ReservedMoveShape.slotParams,a.read_shape xs ha]
  | branch a =>
    have h' : a.rankShape.rankCount+1 ≤ xs.length := h
    have ha : a.rankShape.rankCount ≤ xs.length := by omega
    have hb : 0 < (xs.drop a.rankShape.rankCount).length := by
      rw [List.length_drop]
      omega
    generalize he : xs.drop a.rankShape.rankCount = tail at *
    cases tail with
    | nil => simp at hb
    | cons w ws =>
      simp [MoveSlot.rankShape,ReservedMoveShape.read,MoveSlot.sample,ReservedMoveShape.slotParams,
        a.read_shape xs ha,he]

theorem read_slotParams {v k : ℕ} (s : MoveSlot v k) (w : Fin s.rankShape.rankCount → ℝ) :
    s.rankShape.read (List.ofFn w) = some (s.sample (s.rankShape.slotParams (List.ofFn w))) :=
  s.read_shape _ (by simp)

def slotOfIndex {v k : ℕ} : ReservedMoveIndexV4 v k → Option (MoveSlot v k)
  | .inl (i,j) => if h : i ≠ j then some (.oldPair ⟨(i,j),h⟩) else none
  | .inr (.inl (i, .inl a)) => some (.oldFresh i (.structural a))
  | .inr (.inl (i, .inr a)) => some (.oldFresh i (.free a))
  | .inr (.inr (.inl (a,b))) => some (.separate
      (a.elim AddressSlot.structural AddressSlot.free) (b.elim AddressSlot.structural AddressSlot.free))
  | .inr (.inr (.inr (.inl a))) => some (.same (a.elim AddressSlot.structural AddressSlot.free))
  | .inr (.inr (.inr (.inr a))) => some (.branch (a.elim AddressSlot.structural AddressSlot.free))

def indexOfSlot {v k : ℕ} : MoveSlot v k → ReservedMoveIndexV4 v k
  | .oldPair ij => .inl ij.val
  | .oldFresh i a => .inr (.inl (i, match a with | .structural i => .inl i | .free i => .inr i))
  | .separate a b => .inr (.inr (.inl ((match a with | .structural i => .inl i | .free i => .inr i),
      match b with | .structural i => .inl i | .free i => .inr i)))
  | .same a => .inr (.inr (.inr (.inl (match a with | .structural i => .inl i | .free i => .inr i))))
  | .branch a => .inr (.inr (.inr (.inr (match a with | .structural i => .inl i | .free i => .inr i))))

theorem slotOfIndex_indexOfSlot {v k : ℕ} (s : MoveSlot v k) : slotOfIndex (indexOfSlot s) = some s := by
  cases s with
  | oldPair ij => simp [slotOfIndex, indexOfSlot, ij.property]
  | oldFresh _ a | same a | branch a => cases a <;> rfl
  | separate a b => cases a <;> cases b <;> rfl

theorem indexOfSlot_rankShape {v k : ℕ} (s : MoveSlot v k) :
    reservedMoveShapeV4 (indexOfSlot s) = s.rankShape := by
  cases s with
  | oldPair _ => rfl
  | oldFresh _ a | same a | branch a => cases a <;> rfl
  | separate a b => cases a <;> cases b <;> rfl

theorem slotOfIndex_none_diagonal {v k : ℕ} (b : ReservedMoveIndexV4 v k)
    (h : slotOfIndex b = none) : ∃ i : Fin k, b = .inl (i,i) := by
  rcases b with ⟨i,j⟩ | (⟨i,a⟩ | (⟨a,b⟩ | (a | a)))
  · by_cases he : i = j
    · subst j
      exact ⟨i,rfl⟩
    · simp [slotOfIndex,he] at h
  · cases a <;> simp [slotOfIndex] at h
  · simp [slotOfIndex] at h
  · simp [slotOfIndex] at h
  · simp [slotOfIndex] at h

theorem indexOfSlot_of_read {v k : ℕ} (b : ReservedMoveIndexV4 v k) (s : MoveSlot v k)
    (h : slotOfIndex b = some s) : indexOfSlot s = b := by
  rcases b with ⟨i,j⟩ | (⟨i,a⟩ | (⟨a,b⟩ | (a | a)))
  · by_cases he : i = j
    · simp [slotOfIndex,he] at h
    · simp [slotOfIndex,he] at h
      subst s
      rfl
  · cases a <;> simp [slotOfIndex] at h <;> subst s <;> rfl
  · cases a <;> cases b <;> simp [slotOfIndex] at h <;> subst s <;> rfl
  · cases a <;> simp [slotOfIndex] at h <;> subst s <;> rfl
  · cases a <;> simp [slotOfIndex] at h <;> subst s <;> rfl

end SKUpper.Marked.NativeSchedule
