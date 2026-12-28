module
public import HeatTrimFacts
public import HeatSlotNames

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

namespace CompactForest

def trees : CompactForest X → List (CompactTree X)
  | .nil => []
  | .cons T ts => T :: trees ts

theorem trees_length (ts : CompactForest X) : ts.trees.length=ts.length := by
  induction ts using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T ts _ ih => simp [trees,length,ih,Nat.add_comm]

end CompactForest

namespace CompactTree

mutual

  theorem pivot_spine (x : X) (T : CompactTree X) (h : x∈T.labels) :
      ∃ S : Spine X, ∃ A : Multiset X, T=S.plug (.leaf A) ∧ x∈A := by
    cases T with
    | leaf A => exact ⟨.hole,A,rfl,h⟩
    | fork q ts =>
      obtain ⟨L,U,R,rfl,S,A,rfl,hA⟩ := pivotForest_spine x ts h
      exact ⟨.fork q L S R,A,rfl,hA⟩
  termination_by structural T

  theorem pivotForest_spine (x : X) (ts : CompactForest X) (h : x∈forestLabels ts) :
      ∃ (L : CompactForest X) (U : CompactTree X) (R : CompactForest X),
        ts=L.append (.cons U R) ∧ ∃ S : Spine X, ∃ A : Multiset X, U=S.plug (.leaf A) ∧ x∈A := by
    cases ts with
    | nil => simp [forestLabels] at h
    | cons T ts =>
      rcases Multiset.mem_add.mp h with h|h
      · exact ⟨.nil,T,ts,rfl,pivot_spine x T h⟩
      · obtain ⟨L,U,R,e,hu⟩ := pivotForest_spine x ts h
        exact ⟨.cons T L,U,R,congrArg (CompactForest.cons T) e,hu⟩
  termination_by structural ts
end

end CompactTree

namespace Spine

abbrev NodeSlot (X : Type) := ClockLevel × CompactTree X

def slotsAt (q : ClockLevel) (ts : CompactForest X) : List (NodeSlot X) := ts.trees.map (fun T => (q,T))

def slots : Spine X → List (NodeSlot X)
  | .hole => []
  | .fork q L S R => slotsAt q (L.append R) ++ S.slots

def ofSlots : List (NodeSlot X) → Spine X
  | [] => .hole
  | v::l => slot v.1 v.2 (ofSlots l)

theorem ofSlots_append (l r : List (NodeSlot X)) (T : CompactTree X) :
    (ofSlots (l++r)).plug T = (ofSlots l).plug ((ofSlots r).plug T) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [List.cons_append,ofSlots,slot,plug,CompactForest.append,ih]

theorem filledSlotsAt (q : ClockLevel) (ts : CompactForest X) (hne : ts≠.nil) (T : CompactTree X) :
    Rearranged (.fork q (.cons T ts)) ((ofSlots (slotsAt q ts)).plug T) := by
  induction ts using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => contradiction
  | cons U us _ ih =>
    cases us with
    | nil => exact .refl _
    | cons V vs =>
      let P : CompactForest X := .cons T (.cons V vs)
      have hflat : Rearranged (.fork q (.cons (.fork q P) (.cons U .nil))) (.fork q (P.append (.cons U .nil))) :=
        Rearranged.flat q .nil P (.cons U .nil)
      have hswap : Rearranged (.fork q (P.append (.cons U .nil))) (.fork q (.cons T (.cons U (.cons V vs)))) := by
        have hw := Rearranged.swap q (.cons T .nil) (.cons V vs) (.cons U .nil) .nil
        simpa only [P,CompactForest.append,CompactForest.append_nil] using hw
      exact (hflat.trans hswap).symm.trans (.inside q .nil (.cons U .nil) (ih (by intro h; cases h)))

theorem rearranged_slots (S : Spine X) (T : CompactTree X) (hT : (S.plug T).Reduced) :
    Rearranged (S.plug T) ((ofSlots S.slots).plug T) := by
  induction S with
  | hole => exact .refl _
  | fork q L S R ih =>
    let U := S.plug T
    have hU : U.Reduced := by
      have h (A : CompactForest X) : CompactTree.ReducedForest (A.append (.cons U R)) → U.Reduced := by
        induction A using CompactForest.rec (motive_1 := fun _ => True) with
        | leaf => trivial
        | fork => trivial
        | nil => exact fun h => h.1
        | cons V vs _ ih => exact fun h => ih h.2
      exact h L hT.2
    have hneq : L.append R≠.nil := by
      intro he
      have hA := congrArg CompactForest.length he
      rw [length_append] at hA
      have hh := hT.1
      change 2≤(L.append (.cons U R)).length at hh
      rw [length_append] at hh
      simp only [CompactForest.length] at hh hA
      omega
    have hswap : Rearranged (.fork q (L.append (.cons U R))) (.fork q (.cons U (L.append R))) := by
      simpa only [CompactForest.append,CompactForest.append_assoc] using
        (Rearranged.swap q .nil L (.cons U .nil) R)
    change Rearranged (.fork q (L.append (.cons U R))) ((ofSlots (slotsAt q (L.append R) ++ S.slots)).plug T)
    rw [ofSlots_append]
    exact (hswap.trans (filledSlotsAt q (L.append R) hneq U)).trans ((ih hU).spine _)

end Spine
end
end SKSharp.Heat
