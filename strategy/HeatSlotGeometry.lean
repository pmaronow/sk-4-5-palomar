module
public import HeatPivotSpine

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape CompactTree

variable {X : Type}

theorem forestSlotLabels (l : CompactForest X) : (l.trees.map CompactTree.labels).sum = forestLabels l := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T ts _ ih => simp only [CompactForest.trees,List.map_cons,List.sum_cons,ih,forestLabels]

theorem forestTrees_append (L R : CompactForest X) : (L.append R).trees=L.trees++R.trees := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T ts _ ih => simp only [CompactForest.append,CompactForest.trees,List.cons_append,ih]

theorem slots_labels (S : Spine X) : (S.slots.map (fun v => v.2.labels)).sum = S.labels := by
  induction S with
  | hole => rfl
  | fork p L S R ih =>
    simp only [slots,List.map_append,List.sum_append,ih,slotsAt,List.map_map,Function.comp_def,forestSlotLabels,
      append_labels,labels]
    ac_rfl

theorem ofSlots_labels (l : List (NodeSlot X)) : (ofSlots l).labels = (l.map (fun v => v.2.labels)).sum := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [ofSlots,slot,labels,forestLabels,List.map_cons,List.sum_cons,ih,add_zero,zero_add]
    exact add_comm _ _

theorem mem_slots_labels (l : List (NodeSlot X)) (x : X) :
    x∈(ofSlots l).labels ↔ ∃ v∈l, x∈v.2.labels := by
  rw [ofSlots_labels]
  induction l with
  | nil => simp
  | cons v l ih => simp only [List.map_cons,List.sum_cons,Multiset.mem_add,ih,List.mem_cons]; exact by aesop

theorem mem_ofSlots_plug_labels (l : List (NodeSlot X)) (x : X) (A : Multiset X) :
    x∈((ofSlots l).plug (.leaf A)).labels ↔ x∈A ∨ ∃ v∈l, x∈v.2.labels := by
  rw [plug_labels,Multiset.mem_add,mem_slots_labels,CompactTree.labels,or_comm]

theorem slot_level (p : ClockLevel) (T U : CompactTree X) (x y : X) :
    (slot p T .hole |>.plug U).sharedLevel x y =
      if x∈U.labels ∧ y∈U.labels then U.sharedLevel x y
      else if x∈T.labels ∧ y∈T.labels then T.sharedLevel x y else p := by
  simp only [plug,CompactForest.append,sharedLevel,sharedLevelForest]

theorem slot_share (p : ClockLevel) (T U : CompactTree X) (x y : X) :
    (slot p T .hole |>.plug U).shareLeaf x y ↔ U.shareLeaf x y ∨ T.shareLeaf x y := by
  simp only [plug,CompactForest.append,shareLeaf,shareLeafForest,or_false]

theorem slot_clock (p : ClockLevel) (T U : CompactTree X) {a : ClockLevel} :
    clockOrdered a (shapeOf ((slot p T .hole).plug U)).1 (shapeOf ((slot p T .hole).plug U)).2 ↔
      a≤p ∧ clockOrdered p (shapeOf U).1 (shapeOf U).2 ∧ clockOrdered p (shapeOf T).1 (shapeOf T).2 := by
  simp only [slot,plug,CompactForest.append,shapeOf,forestShapeOf,clockOrdered,forestClockOrdered,and_true]

theorem forest_member_geometry (p : ClockLevel) (L : CompactForest X)
    (h₀ : forestClockOrdered p (forestShapeOf L).1 (forestShapeOf L).2) (h₁ : ReducedForest L)
    (T : CompactTree X) (hT : T∈L.trees) : clockOrdered p (shapeOf T).1 (shapeOf T).2 ∧ T.Reduced := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact False.elim (List.not_mem_nil hT)
  | cons U us _ ih =>
    change T∈U::us.trees at hT
    rcases List.mem_cons.mp hT with rfl|hT
    · exact ⟨h₀.1,h₁.1⟩
    · exact ih h₀.2 h₁.2 hT

private theorem forestReduced_append (L R : CompactForest X) :
    ReducedForest (L.append R) ↔ ReducedForest L ∧ ReducedForest R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp only [CompactForest.append,ReducedForest,true_and]
  | cons T ts _ ih => simp only [CompactForest.append,ReducedForest,ih,and_assoc]

theorem slot_geometry (S : Spine X) (T : CompactTree X) (a : ClockLevel)
    (hs : S.ordered a) (hS : S.sideOrdered) (hT : (S.plug T).Reduced) :
    (S.slots.Pairwise (fun v w => v.1≤w.1)) ∧
      (∀ v∈S.slots, a≤v.1 ∧ clockOrdered v.1 (shapeOf v.2).1 (shapeOf v.2).2 ∧ v.2.Reduced) := by
  induction S generalizing a with
  | hole => simp [slots]
  | fork p L S R ih =>
    have ht : ReducedForest L ∧ (S.plug T).Reduced ∧ ReducedForest R :=
      (forestReduced_append L (.cons (S.plug T) R)).mp hT.2
    have hLR : ReducedForest (L.append R) := (forestReduced_append L R).mpr ⟨ht.1,ht.2.2⟩
    have hl := (forestClockOrdered_shape_append p L R).mpr ⟨hS.1,hS.2.1⟩
    obtain ⟨hOrders,hSub⟩ := ih _ hs.2 hS.2.2 ht.2.1
    have h (v : NodeSlot X) (hv : v∈slotsAt p (L.append R)) : v.1=p ∧
        clockOrdered v.1 (shapeOf v.2).1 (shapeOf v.2).2 ∧ v.2.Reduced := by
      obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hv
      exact ⟨rfl,forest_member_geometry p (L.append R) hl hLR U hu⟩
    refine ⟨List.pairwise_append.mpr ⟨List.pairwise_iff_get.mpr ?_,hOrders,?_⟩,?_⟩
    · intro i j hij
      rw [(h _ (List.get_mem _ _)).1,(h _ (List.get_mem _ _)).1]
    · intro x hx y hy
      rw [(h x hx).1]
      exact (hSub y hy).1
    · intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · exact ⟨hs.1.trans_eq (h v hv).1.symm,(h v hv).2⟩
      · exact ⟨hs.1.trans (hSub v hv).1,(hSub v hv).2⟩

end
end SKSharp.Heat.Spine
