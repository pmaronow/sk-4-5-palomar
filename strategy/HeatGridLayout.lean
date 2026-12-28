module
public import HeatGridShapes
public import HeatCompactClip

@[expose] public section

open Multiset
open scoped Classical

namespace SKSharp.Heat.GridTree
noncomputable section

open CompactShape

variable {X : Type}

mutual
  def shape : {h : ℕ} → GridTree X h → CompactShape X
    | _, .leaf A => .leaf A
    | _, .fork ts => .fork (forestShape ts)
    | _, .delay t _ => shape t
  def forestShape : {h : ℕ} → GridForest X h → CompactForestShape X
    | _, .nil => .nil
    | _, .cons t ts => .cons (shape t) (forestShape ts)
end

mutual
  def clockTuple (q : ℕ → ClockLevel) : {h : ℕ} → (t : GridTree X h) → clocks (shape t)
    | _, .leaf _ => ()
    | _, @GridTree.fork _ j ts => (q (j+1), forestClockTuple q ts)
    | _, .delay t _ => clockTuple q t
  def forestClockTuple (q : ℕ → ClockLevel) : {h : ℕ} → (ts : GridForest X h) → forestClocks (forestShape ts)
    | _, .nil => ()
    | _, .cons t ts => (clockTuple q t, forestClockTuple q ts)
end

mutual
  theorem realize_clockTuple (q : ℕ → ClockLevel) : {h : ℕ} → (t : GridTree X h) →
      realize (shape t) (clockTuple q t) = compact q t
    | _, .leaf _ => rfl
    | _, @GridTree.fork _ j ts =>
      congrArg (CompactTree.fork (q (j+1))) (realize_forestClockTuple q ts)
    | _, .delay t _ => realize_clockTuple q t
  theorem realize_forestClockTuple (q : ℕ → ClockLevel) : {h : ℕ} → (ts : GridForest X h) →
      realizeForest (forestShape ts) (forestClockTuple q ts) = compactForest q ts
    | _, .nil => rfl
    | _, .cons t ts =>
      congrArg₂ CompactForest.cons (realize_clockTuple q t) (realize_forestClockTuple q ts)
end

theorem shapeOf_compact (q : ℕ → ClockLevel) {h : ℕ} (t : GridTree X h) :
    shapeOf (compact q t) = ⟨shape t,clockTuple q t⟩ := by
  rw [← realize_clockTuple q t]
  exact shapeOf_realize _ _

mutual
  theorem map_clockTuple (φ : ClockLevel → ClockLevel) (q : ℕ → ClockLevel) :
      {h : ℕ} → (t : GridTree X h) → mapClocks φ (shape t) (clockTuple q t) = clockTuple (φ ∘ q) t
    | _, .leaf _ => rfl
    | _, @GridTree.fork _ j ts =>
      congrArg (fun p => (φ (q (j+1)),p)) (map_forestClockTuple φ q ts)
    | _, .delay t _ => map_clockTuple φ q t
  theorem map_forestClockTuple (φ : ClockLevel → ClockLevel) (q : ℕ → ClockLevel) :
      {h : ℕ} → (t : GridForest X h) →
      mapForestClocks φ (forestShape t) (forestClockTuple q t) = forestClockTuple (φ ∘ q) t
    | _, .nil => rfl
    | _, .cons t ts => congrArg₂ Prod.mk (map_clockTuple φ q t) (map_forestClockTuple φ q ts)
end

mutual
  theorem ordered_clockTuple {q : ℕ → ClockLevel} (hq : Antitone q) : {h : ℕ} →
      (t : GridTree X h) → ∀ p, p ≤ q h → clockOrdered p (shape t) (clockTuple q t)
    | _, .leaf _, _, _ => trivial
    | _, @GridTree.fork _ j ts, _p, hp =>
      ⟨hp,ordered_forestClockTuple hq ts _ (hq (Nat.le_succ j))⟩
    | _, @GridTree.delay _ j t k, p, hp =>
      ordered_clockTuple hq t p (hp.trans (hq (Nat.le_add_right j k)))
  theorem ordered_forestClockTuple {q : ℕ → ClockLevel} (hq : Antitone q) : {h : ℕ} →
      (t : GridForest X h) → ∀ p, p ≤ q h → forestClockOrdered p (forestShape t) (forestClockTuple q t)
    | _, .nil, _, _ => trivial
    | _, .cons t ts, p, hp => ⟨ordered_clockTuple hq t p hp,ordered_forestClockTuple hq ts p hp⟩
end

end
end SKSharp.Heat.GridTree
