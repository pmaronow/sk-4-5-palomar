module
public import HeatGridEmbed
public import HeatGridLabels
public import RowParity

@[expose] public section

open Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

mutual
  def CompactTree.leafCount : CompactTree X → ℕ
    | .leaf _ => 1
    | .fork _ ts => CompactForest.leafCount ts
  def CompactForest.leafCount : CompactForest X → ℕ
    | .nil => 0
    | .cons t ts => t.leafCount + ts.leafCount
end

mutual
  def CompactTree.occupied : CompactTree X → Prop
    | .leaf _ => True
    | .fork _ ts => ts.length ≠ 0 ∧ CompactForest.occupied ts
  def CompactForest.occupied : CompactForest X → Prop
    | .nil => True
    | .cons t ts => t.occupied ∧ ts.occupied
end

namespace GridTree

open Signed

theorem compact_cast (q : ℕ → ClockLevel) {h h' : ℕ} (e : h=h') (t : GridTree X h) :
    compact q (cast (congrArg (GridTree X) e) t) = compact q t := by
  subst h'
  rfl

theorem leaves_pad (h : ℕ) (A : Signed.Tree X h) (k : ℕ) :
    leaves (h+k) (pad h A k) = leaves h A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change leaves (h+k+1) (pad h A k ::ₘ 0) = _
    simp only [leaves,map_cons,Multiset.map_zero,sum_cons,sum_zero,add_zero,ih]

theorem live_pad (h : ℕ) (A : Signed.Tree X h) (k : ℕ) : Live (h+k) (pad h A k) ↔ Live h A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Live (h+k+1) (pad h A k ::ₘ 0) ↔ _
    simp [Live,ih]

mutual
  theorem leaves_compact (q : ℕ → ClockLevel) : {h : ℕ} → (t : GridTree X h) →
      Signed.leaves h t.expand = (compact q t).leafCount
    | _, .leaf _ => rfl
    | _, .fork ts => leaves_compactForest q ts
    | _, @GridTree.delay _ h t k => (leaves_pad h t.expand k).trans (leaves_compact q t)
  theorem leaves_compactForest (q : ℕ → ClockLevel) : {h : ℕ} → (ts : GridForest X h) →
      ((↑(expandForest ts) : Multiset (Tree X h)).map (Signed.leaves h)).sum = (compactForest q ts).leafCount
    | _, .nil => rfl
    | _, .cons t ts => by
      change ((t.expand ::ₘ (↑(expandForest ts) : Multiset _)).map (leaves _)).sum =
        (compact q t).leafCount + (compactForest q ts).leafCount
      rw [map_cons,sum_cons,leaves_compact q t,leaves_compactForest q ts]
end

mutual
  theorem live_compact (q : ℕ → ClockLevel) : {h : ℕ} → (t : GridTree X h) →
      Live h t.expand ↔ (compact q t).occupied
    | _, .leaf _ => Iff.rfl
    | _, @GridTree.fork _ h ts => by
      change ((↑(expandForest ts) : Multiset (Tree X h)) ≠ 0 ∧ ∀ A ∈ expandForest ts, Live h A) ↔
        ((compactForest q ts).length ≠ 0 ∧ (compactForest q ts).occupied)
      rw [← length_compactForest q ts,live_compactForest q ts]
      exact and_congr_left (fun _ => (not_congr (by
        change ((↑(expandForest ts) : Multiset (Tree X h))=0) ↔ (expandForest ts).length=0
        simp)))
    | _, @GridTree.delay _ h t k => (live_pad h t.expand k).trans (live_compact q t)
  theorem live_compactForest (q : ℕ → ClockLevel) : {h : ℕ} → (ts : GridForest X h) →
      (∀ A ∈ expandForest ts, Live h A) ↔ (compactForest q ts).occupied
    | _, .nil => by simp [expandForest,compactForest,CompactForest.occupied]
    | _, .cons t ts => by
      change (∀ A ∈ t.expand :: expandForest ts, Live _ A) ↔
        (compact q t).occupied ∧ (compactForest q ts).occupied
      rw [List.forall_mem_cons,live_compact q t,live_compactForest q ts]
end

end GridTree
end
end SKSharp.Heat
