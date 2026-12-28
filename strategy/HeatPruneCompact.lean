module
public import HeatPairPrune

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open Signed

variable {X : Type}

mutual

  def CompactTree.trimKeep (keep : X → Prop) : CompactTree X → Option (CompactTree X)
    | .leaf A =>
      let B := A.filter keep
      if B=0 then none else some (.leaf B)
    | .fork q cs =>
      match CompactForest.trimKeep keep cs with
      | .nil => none
      | .cons t .nil => some t
      | .cons t (.cons u us) => some (.fork q (.cons t (.cons u us)))

  def CompactForest.trimKeep (keep : X → Prop) : CompactForest X → CompactForest X
    | .nil => .nil
    | .cons t ts =>
      match CompactTree.trimKeep keep t with
      | none => CompactForest.trimKeep keep ts
      | some u => .cons u (CompactForest.trimKeep keep ts)
end

namespace GridTree

mutual
  def trimKeep (keep : X → Prop) : {n : ℕ} → GridTree X n → Option (GridTree X n)
    | _, .leaf A =>
      let B := A.filter keep
      if B=0 then none else some (.leaf B)
    | _, .fork cs =>
      match trimKeepForest keep cs with
      | .nil => none
      | .cons t .nil => some (.delay t 1)
      | .cons t (.cons u us) => some (.fork (.cons t (.cons u us)))
    | _, .delay t k => (trimKeep keep t).map (fun u => .delay u k)

  def trimKeepForest (keep : X → Prop) : {n : ℕ} → GridForest X n → GridForest X n
    | _, .nil => .nil
    | _, .cons t ts =>
      match trimKeep keep t with
      | none => trimKeepForest keep ts
      | some u => .cons u (trimKeepForest keep ts)
end

def expandOptional {n : ℕ} (T : Option (GridTree X n)) : Tree X n := (T.map expand).getD 0

theorem expand_trimKeep_nonzero (keep : X → Prop) :
    {n : ℕ} → (t : GridTree X n) → ∀ u, t.trimKeep keep = some u → u.expand ≠ 0
  | _, .leaf A, u, h => by
    change (if A.filter keep=0 then none else some (.leaf (A.filter keep))) = some u at h
    by_cases hA : A.filter keep = 0
    · rw [ite_eq_left hA] at h
      cases h
    · rw [ite_eq_right hA] at h
      cases h
      exact hA
  | _, .fork cs, u, h => by
    rw [trimKeep] at h
    cases hf : trimKeepForest keep cs with
    | nil => simp only [hf] at h; cases h
    | cons t ts =>
      rw [hf] at h
      cases ts with
      | nil =>
        cases h
        change t.expand ::ₘ 0 ≠ 0
        exact cons_ne_zero
      | cons t ts =>
        cases h
        simp only [expand,expandForest,← cons_coe]
        exact cons_ne_zero
  | _, .delay t k, u, h => by
    unfold trimKeep at h
    cases hT : trimKeep keep t with
    | none => simp only [hT,Option.map_none] at h; cases h
    | some v =>
      rw [hT,Option.map_some] at h
      cases h
      cases k with
      | zero => exact expand_trimKeep_nonzero keep t v hT
      | succ _ =>
        simp only [expand,pad]
        exact cons_ne_zero

theorem prune_pad (keep : X → Prop) (h : ℕ) (A : Tree X h) (k : ℕ) :
    prune keep (h+k) (pad h A k) =
      if prune keep h A = 0 then 0 else pad h (prune keep h A) k := by
  induction k with
  | zero => by_cases hk : prune keep h A=0 <;> simp [pad,hk]
  | succ k ih =>
    change trim (prune keep (h+k)) (pad h A k ::ₘ 0) = _
    rw [trim_cons,ih,show trim (prune keep (h+k)) 0 = 0 from by simp [trim]]
    by_cases hA : prune keep h A=0
    · simp [hA,graft]
    · have hN : pad h (prune keep h A) k ≠ 0 := by
        cases k with
        | zero => exact hA
        | succ _ => exact cons_ne_zero
      simp [hA,graft,hN]
      rfl

mutual
  theorem expand_trimKeep (keep : X → Prop) : {n : ℕ} → (T : GridTree X n) →
      expandOptional (T.trimKeep keep) = prune keep n T.expand
    | _, .leaf A => by
      change expandOptional (if A.filter keep=0 then none else some (.leaf (A.filter keep))) = A.filter keep
      split_ifs with h
      · exact h.symm
      · rfl
    | _, @GridTree.fork _ n ts => by
      change expandOptional (trimKeep keep (.fork ts)) = trim (prune keep n) (expandForest ts)
      rw [← expand_trimKeepForest keep ts]
      unfold trimKeep
      cases trimKeepForest keep ts with
      | nil => rfl
      | cons a as => cases as <;> rfl
    | _, @GridTree.delay _ n t k => by
      change expandOptional ((trimKeep keep t).map (fun u => .delay u k)) = prune keep (n+k) (pad n t.expand k)
      rw [prune_pad,← expand_trimKeep keep t]
      cases ht : trimKeep keep t with
      | none => simp [expandOptional]
      | some u =>
        have hu := expand_trimKeep_nonzero keep t u ht
        simp only [expandOptional,Option.map_some,Option.getD_some,hu,ite_false]
        rfl

  theorem expand_trimKeepForest (keep : X → Prop) : {n : ℕ} → (ts : GridForest X n) →
      (↑(expandForest (trimKeepForest keep ts)) : Multiset (Tree X n)) =
        trim (prune keep n) (expandForest ts : Multiset _)
    | _, .nil => by simp [trimKeepForest,expandForest,trim]
    | _, .cons t ts => by
      change (↑(expandForest (trimKeepForest keep (.cons t ts))) : Multiset _) =
        trim (prune keep _) (t.expand ::ₘ (expandForest ts : Multiset _))
      rw [trim_cons,← expand_trimKeep keep t,← expand_trimKeepForest keep ts]
      rw [trimKeepForest]
      cases ht : trimKeep keep t with
      | none => simp [expandOptional,graft]
      | some u =>
        have hu := expand_trimKeep_nonzero keep t u ht
        simp only [expandOptional,Option.map_some,Option.getD_some,graft,hu,ite_false]
        rfl
end

mutual
  theorem compact_trimKeep (q : ℕ → ClockLevel) (keep : X → Prop) : {n : ℕ} → (T : GridTree X n) →
      (T.trimKeep keep).map (compact q) = (T.compact q).trimKeep keep
    | _, .leaf A => by
      simp only [trimKeep,compact,CompactTree.trimKeep]
      split_ifs <;> rfl
    | _, .fork ts => by
      unfold trimKeep compact CompactTree.trimKeep
      rw [← compact_trimKeepForest q keep ts]
      cases trimKeepForest keep ts with
      | nil => rfl
      | cons a as => cases as <;> rfl
    | _, .delay t _ => by
      rw [trimKeep,compact,← compact_trimKeep q keep t]
      cases trimKeep keep t <;> rfl

  theorem compact_trimKeepForest (q : ℕ → ClockLevel) (keep : X → Prop) : {n : ℕ} → (ts : GridForest X n) →
      compactForest q (trimKeepForest keep ts) = (compactForest q ts).trimKeep keep
    | _, .nil => rfl
    | _, .cons t ts => by
      simp only [trimKeepForest,compactForest,CompactForest.trimKeep]
      rw [← compact_trimKeep q keep t]
      cases trimKeep keep t with
      | none =>
        simpa only [Option.map_none] using compact_trimKeepForest q keep ts
      | some u =>
        change CompactForest.cons (compact q u) (compactForest q (trimKeepForest keep ts)) =
          .cons (compact q u) ((compactForest q ts).trimKeep keep)
        rw [compact_trimKeepForest q keep ts]
end

end GridTree
end
end SKSharp.Heat
