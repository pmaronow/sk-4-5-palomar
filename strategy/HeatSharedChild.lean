module
public import HeatSlotGeometry

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree

variable {X : Type}

namespace CompactForest

theorem label_mem_trees (ts : CompactForest X) (x : X) :
    x∈forestLabels ts ↔ ∃ U∈ts.trees, x∈U.labels := by
  induction ts using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [forestLabels,trees]
  | cons T ts _ ih =>
    simp only [forestLabels,trees,List.mem_cons,Multiset.mem_add,ih]
    exact by aesop

theorem unique_label_child {ts : CompactForest X} (hn : (forestLabels ts).Nodup) {x : X}
    {U V : CompactTree X} (hu : U∈ts.trees) (hv : V∈ts.trees) (hU : x∈U.labels) (hV : x∈V.labels) : U=V := by
  induction ts using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact False.elim (List.not_mem_nil hu)
  | cons T ts _ ih =>
    change (T.labels+forestLabels ts).Nodup at hn
    obtain ⟨_,hn,hd⟩ := Multiset.nodup_add.mp hn
    change U∈T::ts.trees at hu
    change V∈T::ts.trees at hv
    rcases List.mem_cons.mp hu with he|hu <;> rcases List.mem_cons.mp hv with he'|hv
    · exact he.trans he'.symm
    · subst U
      exact False.elim (Multiset.disjoint_left.mp hd hU ((label_mem_trees ts x).mpr ⟨_,hv,hV⟩))
    · subst V
      exact False.elim (Multiset.disjoint_left.mp hd hV ((label_mem_trees ts x).mpr ⟨_,hu,hU⟩))
    · exact ih hn hu hv

theorem locate_tree (T : CompactTree X) (ts : CompactForest X) (h : T∈ts.trees) :
    ∃ L R : CompactForest X, ts=L.append (.cons T R) := by
  induction ts using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact False.elim (List.not_mem_nil h)
  | cons U us _ ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨.nil,us,rfl⟩
    · obtain ⟨L,R,e⟩ := ih h
      exact ⟨.cons U L,R,congrArg (CompactForest.cons U) e⟩

theorem sameChild_level {ts : CompactForest X} (hn : (forestLabels ts).Nodup) (p : ClockLevel)
    {x y : X} {T : CompactTree X} (hT : T∈ts.trees) (hx : x∈T.labels) (hy : y∈T.labels) :
    sharedLevelForest x y p ts = T.sharedLevel x y := by
  induction ts using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact False.elim (List.not_mem_nil hT)
  | cons U us _ ih =>
    rcases List.mem_cons.mp hT with rfl|hT
    · exact ite_eq_left ⟨hx,hy⟩
    · have hh := Multiset.nodup_add.mp hn
      rw [sharedLevelForest,ite_eq_right (fun h => Multiset.disjoint_left.mp hh.2.2 h.1
        ((label_mem_trees us x).mpr ⟨T,hT,hx⟩))]
      exact ih hh.2.1 hT

theorem noSameChild_level (ts : CompactForest X) (p : ClockLevel) (x y : X)
    (h : ∀ T∈ts.trees, ¬(x∈T.labels ∧ y∈T.labels)) : sharedLevelForest x y p ts=p := by
  induction ts using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T ts _ ih =>
    rw [sharedLevelForest,ite_eq_right (h T List.mem_cons_self)]
    exact ih (fun U hU => h U (List.mem_cons_of_mem _ hU))

theorem distinctChildren_level {ts : CompactForest X} (hn : (forestLabels ts).Nodup) (p : ClockLevel)
    {x y : X} {T U : CompactTree X} (hT : T∈ts.trees) (hU : U∈ts.trees) (hTU : T≠U)
    (hx : x∈T.labels) (hy : y∈U.labels) : (.fork p ts : CompactTree X).sharedLevel x y=p := by
  refine noSameChild_level ts p x y fun V hv h => hTU ?_
  exact (unique_label_child hn hT hv hx h.1).trans (unique_label_child hn hv hU h.2 hy)

end CompactForest

namespace Spine

theorem level_in_plug (S : Spine X) (T : CompactTree X) (hN : (S.plug T).labels.Nodup)
    {x y : X} (hx : x∈T.labels) (hy : y∈T.labels) :
    (S.plug T).sharedLevel x y=T.sharedLevel x y := by
  induction S with
  | hole => rfl
  | fork p L S R ih =>
    let U := S.plug T
    have hU (z : X) (hz : z∈T.labels) : z∈U.labels := by rw [plug_labels]; exact Multiset.mem_add.mpr (.inr hz)
    have hMem : U∈(L.append (.cons U R)).trees := by
      rw [forestTrees_append]
      exact List.mem_append.mpr (.inr List.mem_cons_self)
    have hNU : U.labels.Nodup := by
      simp only [plug,CompactTree.labels,append_labels,forestLabels,Multiset.nodup_add] at hN
      exact hN.2.1.1
    exact (CompactForest.sameChild_level hN p hMem (hU x hx) (hU y hy)).trans (ih hNU)

end Spine

namespace CompactTree

theorem splitPair_fork (T : CompactTree X) (hn : T.labels.Nodup) {x y : X}
    (hx : x∈T.labels) (hy : y∈T.labels) (hXY : ¬T.shareLeaf x y) :
    ∃ (S : Spine X) (p : ClockLevel) (P : CompactForest X) (U V : CompactTree X),
      T = S.plug (.fork p P) ∧ U∈P.trees ∧ V∈P.trees ∧ U≠V ∧ x∈U.labels ∧ y∈V.labels ∧
      T.sharedLevel x y=p := by
  induction T using CompactTree.rec (motive_2 := fun ts => ∀ U∈ts.trees,
    U.labels.Nodup → x∈U.labels → y∈U.labels → ¬U.shareLeaf x y →
    ∃ (S : Spine X) (p : ClockLevel) (P : CompactForest X) (U' V' : CompactTree X),
      U = S.plug (.fork p P) ∧ U'∈P.trees ∧ V'∈P.trees ∧ U'≠V' ∧ x∈U'.labels ∧ y∈V'.labels ∧
      U.sharedLevel x y=p) with
  | leaf A => exact False.elim (hXY ⟨hx,hy⟩)
  | fork p P ih =>
    obtain ⟨U,hU,hxU⟩ := (CompactForest.label_mem_trees P x).mp hx
    obtain ⟨V,hV,hyV⟩ := (CompactForest.label_mem_trees P y).mp hy
    by_cases he : U=V
    · subst V
      obtain ⟨L,R,e⟩ := CompactForest.locate_tree U P hU
      have hnU : U.labels.Nodup := by
        change (forestLabels P).Nodup at hn
        rw [e,Spine.append_labels,forestLabels,Multiset.nodup_add,Multiset.nodup_add] at hn
        exact hn.2.1.1
      have hs : ¬ U.shareLeaf x y := by
        intro h
        rw [show (fork p P : CompactTree X).shareLeaf x y = shareLeafForest x y P from rfl,
          e,propext (Rearranged.append_share x y L _),shareLeafForest] at hXY
        exact hXY (.inr (.inl h))
      obtain ⟨S,q,Q,U',V',e',hU',hV',hUV',hxU',hyV',hLevel⟩ := ih U hU hnU hxU hyV hs
      refine ⟨.fork p L S R,q,Q,U',V',?_,hU',hV',hUV',hxU',hyV',?_⟩
      · rw [Spine.plug,← e',e]
      · exact (CompactForest.sameChild_level hn p hU hxU hyV).trans hLevel
    · exact ⟨.hole,p,P,U,V,rfl,hU,hV,he,hxU,hyV,CompactForest.distinctChildren_level hn p hU hV he hxU hyV⟩
  | nil =>
    rename_i U hU hn hx hy hs
    exact False.elim (List.not_mem_nil hU)
  | cons U us ihU ih =>
    rename_i V hV hn hx hy hs
    change V∈U::us.trees at hV
    rcases List.mem_cons.mp hV with he|hV
    · subst V
      exact ihU hn hx hy hs
    · exact ih V hV hn hx hy hs

end CompactTree
end
end SKSharp.Heat
