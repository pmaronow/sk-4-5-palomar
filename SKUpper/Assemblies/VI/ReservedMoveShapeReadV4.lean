module

public import SKUpper.Definitions.Local.VI.ReservedPairedSourceV3

@[expose] public section
namespace SKUpper

def ReservedAddressShape.ofNative {v : ℕ} : AddressChoice v → ReservedAddressShape
  | .inl i => .structural i.val
  | .inr (i, _) => .free i.val

theorem ReservedAddressShape.rankCount_ofNative {v : ℕ} (b : AddressChoice v) :
    (ReservedAddressShape.ofNative b).rankCount = (Marked.SourceMoves.choiceRanks b).length := by
  rcases b with i | ⟨i,w⟩ <;> rfl

theorem ReservedAddressShape.read_ofNative_append {v : ℕ} (b : AddressChoice v)
    (tail : List ℝ) :
    (ReservedAddressShape.ofNative b).read (Marked.SourceMoves.choiceRanks b ++ tail) = some b := by
  rcases b with i | ⟨i,w⟩
  · simp [ofNative, read, i.isLt]
  · simp [ofNative, read, Marked.SourceMoves.choiceRanks, i.isLt]

theorem ReservedAddressShape.ofNative_of_read {v : ℕ} {shape : ReservedAddressShape}
    {ranks : List ℝ} {b : AddressChoice v} (h : shape.read ranks = some b) : ofNative b = shape := by
  cases shape with
  | structural i =>
      by_cases hi : i < v+1
      · simp only [read, dite_eq_left hi, Option.some.injEq] at h
        subst b
        rfl
      · simp [read, hi] at h
  | free i =>
      by_cases hi : i < v+1
      · simp only [read, dite_eq_left hi] at h
        cases hr : ranks.head? with
        | none => simp [hr] at h
        | some w =>
            rw [hr] at h
            have hh : (Sum.inr (⟨i,hi⟩,w) : AddressChoice v) = b := Option.some.inj h
            subst b
            rfl
      · simp [read, hi] at h

def ReservedMoveShape.ofNative {v k : ℕ} : WithinMove v k → ReservedMoveShape
  | .oldPair i j _ => .oldPair i.val j.val
  | .oldFresh i a => .oldFresh i.val (ReservedAddressShape.ofNative a)
  | .separate a b => .separate (ReservedAddressShape.ofNative a) (ReservedAddressShape.ofNative b)
  | .same a => .same (ReservedAddressShape.ofNative a)
  | .branch a _ => .branch (ReservedAddressShape.ofNative a)

theorem ReservedMoveShape.rankCount_ofNative {v k : ℕ} (u : WithinMove v k) :
    (ReservedMoveShape.ofNative u).rankCount = (Marked.SourceMoves.moveRanks u).length := by
  cases u <;> simp [ofNative, rankCount, Marked.SourceMoves.moveRanks, ReservedAddressShape.rankCount_ofNative]

theorem ReservedMoveShape.read_ofNative_append {v k : ℕ} (u : WithinMove v k)
    (tail : List ℝ) :
    (ReservedMoveShape.ofNative u).read (Marked.SourceMoves.moveRanks u ++ tail) = some u := by
  cases u with
  | oldPair i j h => simp [ofNative, read, i.isLt, j.isLt, h]
  | oldFresh i a =>
      simp [ofNative, read, Marked.SourceMoves.moveRanks, i.isLt, ReservedAddressShape.read_ofNative_append]
  | separate a b =>
      simp only [ofNative, read, Marked.SourceMoves.moveRanks, List.append_assoc]
      rw [ReservedAddressShape.read_ofNative_append, ReservedAddressShape.rankCount_ofNative,
        List.drop_left, ReservedAddressShape.read_ofNative_append]
      rfl
  | same a => simp [ofNative, read, Marked.SourceMoves.moveRanks, ReservedAddressShape.read_ofNative_append]
  | branch a w =>
      simp only [ofNative, read, Marked.SourceMoves.moveRanks, List.append_assoc]
      rw [ReservedAddressShape.read_ofNative_append, ReservedAddressShape.rankCount_ofNative,
        List.drop_left]
      rfl

theorem ReservedMoveShape.ofNative_of_read {v k : ℕ} {shape : ReservedMoveShape}
    {ranks : List ℝ} {u : WithinMove v k} (h : shape.read ranks = some u) : ofNative u = shape := by
  cases shape with
  | oldPair i j =>
      by_cases hi : i < k
      · by_cases hj : j < k
        · by_cases hij : i = j
          · simp [read, hj, hij] at h
          · simp [read, hi, hj, hij] at h
            subst u
            rfl
        · simp [read, hi, hj] at h
      · simp [read, hi] at h
  | oldFresh i a =>
      by_cases hi : i < k
      · cases ha : a.read (v := v) ranks with
        | none => simp [read, hi, ha] at h
        | some b =>
            simp [read, hi, ha] at h
            subst u
            simp [ofNative, ReservedAddressShape.ofNative_of_read ha]
      · simp [read, hi] at h
  | separate a b =>
      cases ha : a.read (v := v) ranks with
      | none => simp [read, ha] at h
      | some x =>
          cases hb : b.read (v := v) (ranks.drop a.rankCount) with
          | none => simp [read, ha, hb] at h
          | some y =>
              simp [read, ha, hb] at h
              subst u
              simp [ofNative, ReservedAddressShape.ofNative_of_read ha, ReservedAddressShape.ofNative_of_read hb]
  | same a =>
      cases ha : a.read (v := v) ranks with
      | none => simp [read, ha] at h
      | some x =>
          simp [read, ha] at h
          subst u
          simp [ofNative, ReservedAddressShape.ofNative_of_read ha]
  | branch a =>
      cases ha : a.read (v := v) ranks with
      | none => simp [read, ha] at h
      | some x =>
          cases hw : (ranks.drop a.rankCount).head? with
          | none => simp [read, ha, hw] at h
          | some w =>
              simp [read, ha, hw] at h
              subst u
              simp [ofNative, ReservedAddressShape.ofNative_of_read ha]

theorem ReservedAddressShape.read_append_of_rankCount_le {v : ℕ} (s : ReservedAddressShape)
    (rank tail : List ℝ) (h : s.rankCount ≤ rank.length) :
    s.read (v := v) (rank ++ tail) = s.read rank := by
  cases s with
  | structural => rfl
  | free i =>
      cases rank with
      | nil => simp [rankCount] at h
      | cons r rs => rfl

theorem ReservedMoveShape.read_append_of_rankCount_le {v k : ℕ} (s : ReservedMoveShape)
    (rank tail : List ℝ) (h : s.rankCount ≤ rank.length) :
    s.read (v := v) (k := k) (rank ++ tail) = s.read rank := by
  cases s with
  | oldPair => rfl
  | oldFresh i a =>
      simp only [rankCount] at h
      simp only [read, a.read_append_of_rankCount_le rank tail h]
  | separate a b =>
      simp only [rankCount] at h
      have ha : a.rankCount ≤ rank.length := by omega
      have hb : b.rankCount ≤ (rank.drop a.rankCount).length := by simp only [List.length_drop]; omega
      simp only [read, List.drop_append_of_le_length ha, a.read_append_of_rankCount_le rank tail ha,
        b.read_append_of_rankCount_le (rank.drop a.rankCount) tail hb]
  | same a =>
      simp only [rankCount] at h
      simp only [read, a.read_append_of_rankCount_le rank tail h]
  | branch a =>
      simp only [rankCount] at h
      have ha : a.rankCount ≤ rank.length := by omega
      have hb : (rank.drop a.rankCount) ≠ [] := by
        intro hn
        have hlen := congrArg List.length hn
        simp only [List.length_drop, List.length_nil] at hlen
        omega
      simp only [read, List.drop_append_of_le_length ha, a.read_append_of_rankCount_le rank tail ha,
        List.head?_append_of_ne_nil (rank.drop a.rankCount) hb]

end SKUpper
