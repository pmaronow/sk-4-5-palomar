module
public import HeatPairRoles

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree

variable {X : Type}

namespace CompactForest

theorem forkNodes_append (L R : CompactForest X) :
    forestForkNodes (L.append R) = forestForkNodes L ∪ forestForkNodes R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp only [CompactForest.append,forestForkNodes,Finset.empty_union]
  | cons T ts _ ih => simp only [CompactForest.append,forestForkNodes,ih,Finset.union_assoc]

end CompactForest

namespace Rearranged

theorem forkNodes_eq {T U : CompactTree X} (h : Rearranged T U) : T.forkNodes=U.forkNodes := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | inside p l r h ih => simp only [forkNodes,CompactForest.forkNodes_append,forestForkNodes,ih]
  | swap p l a b r =>
    simp only [forkNodes,CompactForest.forkNodes_append]
    congr 1
    ac_rfl
  | flat p l b r =>
    simp only [forkNodes,CompactForest.forkNodes_append,forestForkNodes,Finset.insert_eq,
      Finset.union_assoc]
    ext q
    simp only [Finset.mem_union,Finset.mem_singleton]
    tauto

end Rearranged

namespace CompactTree

mutual
  theorem sharedLevel_comm (a b : X) (T : CompactTree X) : T.sharedLevel a b=T.sharedLevel b a := by
    cases T with
    | leaf => rfl
    | fork p ts => exact sharedLevelForest_comm a b p ts
  termination_by structural T
  theorem sharedLevelForest_comm (a b : X) (p : ClockLevel) (ts : CompactForest X) :
      sharedLevelForest a b p ts=sharedLevelForest b a p ts := by
    cases ts with
    | nil => rfl
    | cons T ts =>
      simp only [sharedLevelForest,propext (and_comm : (a∈T.labels ∧ b∈T.labels) ↔ _),
        sharedLevel_comm a b T,sharedLevelForest_comm a b p ts]
  termination_by structural ts
end

mutual
  theorem shareLeaf_comm (a b : X) (T : CompactTree X) : T.shareLeaf a b ↔ T.shareLeaf b a := by
    cases T with
    | leaf => exact and_comm
    | fork p ts => exact shareLeafForest_comm a b ts
  termination_by structural T
  theorem shareLeafForest_comm (a b : X) (ts : CompactForest X) : shareLeafForest a b ts ↔ shareLeafForest b a ts := by
    cases ts with
    | nil => exact Iff.rfl
    | cons T ts => exact or_congr (shareLeaf_comm a b T) (shareLeafForest_comm a b ts)
  termination_by structural ts
end

end CompactTree

namespace Spine

open CompactShape

theorem slot_time_mem {S : Spine X} {T : CompactTree X} {v : NodeSlot X} (hv : v∈S.slots) :
    v.1∈(S.plug T).forkNodes := by
  induction S with
  | hole => exact False.elim (List.not_mem_nil hv)
  | fork p L S R ih =>
    rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hv
      exact Finset.mem_insert_self _ _
    · change v.1∈insert p (forestForkNodes (L.append (.cons (S.plug T) R)))
      rw [CompactForest.forkNodes_append,forestForkNodes]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _ (ih hv)))

def orderedTwo (v u : NodeSlot X) : List (NodeSlot X) := if v.1≤u.1 then [v,u] else [u,v]

theorem orderedTwo_perm (v u : NodeSlot X) : ([v,u] : List (NodeSlot X)).Perm (orderedTwo v u) := by
  unfold orderedTwo
  split
  · exact List.Perm.refl _
  · exact List.Perm.swap ..

theorem orderedTwo_order (v u : NodeSlot X) : (orderedTwo v u).Pairwise (fun v u => v.1≤u.1) := by
  unfold orderedTwo
  split
  · next h => simpa using h
  · next h => simpa using (lt_of_not_ge h).le

theorem orderedTwo_rearranged (v : NodeSlot X) (p : ClockLevel) {U V : CompactTree X}
    (h : Rearranged U V) (T : CompactTree X) :
    Rearranged ((ofSlots (orderedTwo v (p,U))).plug T) ((ofSlots (orderedTwo v (p,V))).plug T) := by
  by_cases hp : v.1≤p
  · simp only [orderedTwo,ite_eq_left hp]
    exact (Rearranged.inside p (.cons T .nil) .nil h).spine (slot v.1 v.2 .hole)
  · simp only [orderedTwo,ite_eq_right hp]
    exact Rearranged.inside p (.cons ((slot v.1 v.2 .hole).plug T) .nil) .nil h

def orderedThree (a b y : NodeSlot X) : List (NodeSlot X) :=
  if y.1≤a.1 then [y,a,b] else if y.1≤b.1 then [a,y,b] else [a,b,y]

theorem orderedThree_perm (a b y : NodeSlot X) : ([y,a,b] : List (NodeSlot X)).Perm (orderedThree a b y) := by
  unfold orderedThree
  split_ifs
  · exact List.Perm.refl _
  · exact List.Perm.swap ..
  · exact (List.perm_middle (a := y) (l₁ := [a,b]) (l₂ := [])).symm

theorem orderedThree_order (a b y : NodeSlot X) (h : a.1≤b.1) :
    (orderedThree a b y).Pairwise (fun v u => v.1≤u.1) := by
  unfold orderedThree
  split_ifs with ha hb
  · simp [ha,ha.trans h,h]
  · simp [(lt_of_not_ge ha).le,h,hb]
  · simp [(lt_of_not_ge ha).le,(lt_of_not_ge hb).le,h]

end Spine
end
end SKSharp.Heat
