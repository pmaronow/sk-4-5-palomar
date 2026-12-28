module
public import KScalarWindowPair
public import HeatTrimSelected
public import SpineLevel

@[expose] public section

open MeasureTheory Set Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree
local infixr:65 " +++ " => CompactForest.append

variable {X : Type}

theorem Spine.omitsOutside_of_plug_nodup (S : Spine X) (T : CompactTree X)
    (hn : (S.plug T).labels.Nodup) {x : X} (hx : x ∈ T.labels) :
    S.omitsOutside x := by
  induction S with
  | hole => trivial
  | fork p L S R ih =>
    simp only [Spine.plug,CompactTree.labels,Spine.append_labels,forestLabels,Multiset.nodup_add] at hn
    have hx' : x∈(S.plug T).labels := S.mem_plug T hx
    exact ⟨fun h => Multiset.disjoint_left.mp hn.2.2 h (mem_add.mpr (Or.inl hx')),
      ih hn.2.1.1,fun h => Multiset.disjoint_left.mp hn.2.1.2.2 hx' h⟩

theorem Spine.mem_of_sharedLevel_excluded (S : Spine X) (T : CompactTree X)
    (q : ClockLevel) (hq : q<1) (hS : S.excludesClock q) (x y : X)
    (hx : x ∈ (S.plug T).labels) (hy : y ∈ (S.plug T).labels)
    (h : (S.plug T).sharedLevel x y=q) :
    x∈T.labels ∧ y∈T.labels := by
  induction S with
  | hole => exact ⟨hx,hy⟩
  | fork p L S R ih =>
    simp only [Spine.excludesClock] at hS
    simp only [Spine.plug,sharedLevel,Rearranged.append_level] at h
    have he : sharedLevelForest x y p (.cons (S.plug T) R)=q := by
      by_contra hn
      exact CompactForest.sharedLevel_ne_noClock q hq x y _ hn L hS.2.1 h
    rw [sharedLevelForest] at he
    split at he
    · next hm => exact ih hS.2.2.1 hm.1 hm.2 he
    · exact False.elim (CompactForest.sharedLevel_ne_noClock q hq x y _ hS.1.symm R hS.2.2.2 he)

def Spine.stemBefore (q : ClockLevel) : Spine X → Prop
  | .hole => True
  | .fork p _ S _ => p<q ∧ S.stemBefore q

theorem Spine.sharedLevel_cross_lt (S : Spine X) (T : CompactTree X)
    (q : ClockLevel) (hS : S.stemBefore q) (hn : (S.plug T).labels.Nodup)
    {x y : X} (hx : x∈T.labels) (hy : y∉T.labels) (hY : y∈(S.plug T).labels) :
    (S.plug T).sharedLevel x y<q := by
  induction S with
  | hole => exact False.elim (hy hY)
  | fork p L S R ih =>
    have hSide := (Spine.fork p L S R).omitsOutside_of_plug_nodup T hn hx
    have hx' : x∈(S.plug T).labels := S.mem_plug T hx
    have h₁ : ¬(x∈forestLabels L ∧ y∈forestLabels L) := fun h => hSide.1 h.1
    have h₂ : ¬(x∈forestLabels R ∧ y∈forestLabels R) := fun h => hSide.2.2 h.1
    simp only [Spine.plug,sharedLevel,Rearranged.append_level,Rearranged.skip _ h₁,sharedLevelForest]
    split_ifs with h
    · have hN : (S.plug T).labels.Nodup := by
        simp only [Spine.plug,CompactTree.labels,Spine.append_labels,forestLabels,Multiset.nodup_add] at hn
        exact hn.2.1.1
      exact ih hS.2 hN h.2
    · rw [Rearranged.skip _ h₂]
      exact hS.1

mutual
  theorem CompactTree.forksAtLeast_of_ordered {a : ClockLevel} (T : CompactTree X)
      (h : Deletion.Ordered a T) : T.forksAtLeast a := by
    cases T with
    | leaf => trivial
    | fork p cs =>
      exact ⟨h.1,SKSharp.Scalar.forestAtLeast_mono a p h.1 cs
        (CompactForest.forestAtLeast_of_ordered cs h.2)⟩
  termination_by structural T

  theorem CompactForest.forestAtLeast_of_ordered {a : ClockLevel} (cs : CompactForest X)
      (h : Deletion.OrderedForest a cs) : CompactTree.forestAtLeast a cs := by
    cases cs with
    | nil => trivial
    | cons T ts => exact ⟨CompactTree.forksAtLeast_of_ordered T h.1,CompactForest.forestAtLeast_of_ordered ts h.2⟩
  termination_by structural cs
end

mutual
  theorem CompactTree.exists_fork_context (T : CompactTree X) (q : ClockLevel) (h : q∈T.forkNodes) :
      ∃ (S : Spine X) (cs : CompactForest X), T=S.plug (.fork q cs) := by
    cases T with
    | leaf => simp [CompactTree.forkNodes] at h
    | fork p cs =>
      rcases Finset.mem_insert.mp h with he|he
      · subst p
        exact ⟨.hole,cs,rfl⟩
      · obtain ⟨L,S,R,ds,hs⟩ := CompactForest.exists_fork_context cs q he
        exact ⟨.fork p L S R,ds,congrArg (CompactTree.fork p) hs⟩
  termination_by structural T

  theorem CompactForest.exists_fork_context (cs : CompactForest X) (q : ClockLevel)
      (h : q∈CompactTree.forestForkNodes cs) :
      ∃ (L : CompactForest X) (S : Spine X) (R ds : CompactForest X),
        cs=L +++ .cons (S.plug (.fork q ds)) R := by
    cases cs with
    | nil => simp [CompactTree.forestForkNodes] at h
    | cons T ts =>
      rcases Finset.mem_union.mp h with he|he
      · obtain ⟨S,ds,hs⟩ := CompactTree.exists_fork_context T q he
        exact ⟨.nil,S,ts,ds,congrArg (fun U => CompactForest.cons U ts) hs⟩
      · obtain ⟨L,S,R,ds,hs⟩ := CompactForest.exists_fork_context ts q he
        exact ⟨.cons T L,S,R,ds,congrArg (CompactForest.cons T) hs⟩
  termination_by structural cs
end

theorem CompactTree.root_split_realized (q : ClockLevel) (cs : CompactForest X)
    (h : (CompactTree.fork q cs).Reduced) (hn : (CompactTree.fork q cs).labels.Nodup) :
    ∃ x y : X, x≠y ∧ x∈forestLabels cs ∧ y∈forestLabels cs ∧
      ¬(CompactTree.fork q cs).shareLeaf x y ∧ (CompactTree.fork q cs).sharedLevel x y=q := by
  cases cs with
  | nil => have he := h.1; simp [CompactForest.length] at he
  | cons A as =>
    cases as with
    | nil => have he := h.1; simp [CompactForest.length] at he
    | cons B bs =>
      obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero (CompactTree.reduced_labels_ne_zero h.2.1)
      obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero (CompactTree.reduced_labels_ne_zero h.2.2.1)
      have hN : (A.labels+(B.labels+forestLabels bs)).Nodup := hn
      have hD := (Multiset.nodup_add.mp hN).2.2
      have hy' : y∈B.labels+forestLabels bs := mem_add.mpr (.inl hy)
      have hxNo : x∉B.labels+forestLabels bs := Multiset.disjoint_left.mp hD hx
      have hyNo : y∉A.labels := fun h => Multiset.disjoint_left.mp hD h hy'
      refine ⟨x,y,fun h => hxNo (h.symm ▸ hy'),mem_add.mpr (.inl hx),mem_add.mpr (.inr hy'),?_,?_⟩
      · intro hS
        rcases hS with hS|hS
        · exact hyNo (SKSharp.Scalar.shareLeaf_mem_labels x y A hS).2
        · exact hxNo (SKSharp.Scalar.shareLeafForest_mem_labels x y (.cons B bs) hS).1
      · simp only [sharedLevel,sharedLevelForest,hyNo,and_false,ite_false]
        exact Rearranged.skip q (l := .cons B bs) (fun h => hxNo h.1)

theorem CompactTree.fork_realized_by_pair (T : CompactTree X) (h : T.Reduced) (hn : T.labels.Nodup)
    (q : ClockLevel) (hq : q∈T.forkNodes) :
    ∃ x y : X, x≠y ∧ x∈T.labels ∧ y∈T.labels ∧ ¬T.shareLeaf x y ∧ T.sharedLevel x y=q := by
  obtain ⟨S,cs,rfl⟩ := T.exists_fork_context q hq
  let R := CompactTree.fork q cs
  have hN : R.labels.Nodup := by
    rw [Spine.plug_labels] at hn
    exact (Multiset.nodup_add.mp hn).2.1
  obtain ⟨x,y,hxy,hx,hy,hSep,hLev⟩ := CompactTree.root_split_realized q cs (S.plug_reduced R h) hN
  have hOut := S.omitsOutside_of_plug_nodup R hn hy
  refine ⟨x,y,hxy,S.mem_plug R hx,S.mem_plug R hy,?_,?_⟩
  · exact fun he => hSep ((S.shareLeaf_plug R x y hOut).mp he)
  · exact (S.sharedLevel_plug R x y hx hy hOut).trans hLev

end
end SKSharp.Heat
