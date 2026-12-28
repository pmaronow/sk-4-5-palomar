module
public import HeatSharedChild

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree

variable {X : Type}

namespace CompactForest

theorem label_le_of_mem_trees {ts : CompactForest X} {T : CompactTree X} (hT : T∈ts.trees) :
    T.labels≤forestLabels ts := by
  induction ts using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact False.elim (List.not_mem_nil hT)
  | cons V vs _ ih =>
    rcases List.mem_cons.mp hT with rfl|hT
    · exact le_add_of_nonneg_right (zero_le _)
    · exact (ih hT).trans (le_add_of_nonneg_left (zero_le _))

theorem reduced_of_mem_trees {ts : CompactForest X} (h : ReducedForest ts) {T : CompactTree X} (hT : T∈ts.trees) :
    T.Reduced := by
  induction ts using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact False.elim (List.not_mem_nil hT)
  | cons V vs _ ih =>
    rcases List.mem_cons.mp hT with rfl|hT
    · exact h.1
    · exact ih h.2 hT

end CompactForest

namespace Spine

def compose : Spine X → Spine X → Spine X
  | .hole, S => S
  | .fork p l s r, U => .fork p l (s.compose U) r

theorem compose_plug (S U : Spine X) (T : CompactTree X) : (S.compose U).plug T = S.plug (U.plug T) := by
  induction S with
  | hole => rfl
  | fork p l s r ih => simp only [compose,plug,ih]

theorem compose_slots (S U : Spine X) : (S.compose U).slots=S.slots++U.slots := by
  induction S with
  | hole => rfl
  | fork p l s r ih => simp only [compose,slots,ih,List.append_assoc]

theorem plug_reduced (S : Spine X) (T : CompactTree X) (h : (S.plug T).Reduced) : T.Reduced := by
  induction S with
  | hole => exact h
  | fork p l s r ih =>
    apply ih
    exact CompactForest.reduced_of_mem_trees h.2 (by rw [forestTrees_append]; exact List.mem_append.mpr (.inr List.mem_cons_self))

theorem labels_le_plug (S : Spine X) (T : CompactTree X) : T.labels≤(S.plug T).labels := by
  rw [plug_labels]
  exact le_add_of_nonneg_left (zero_le _)

def PureCompanion (T : CompactTree X) (x y : X) (q : ClockLevel) : Prop :=
  ∃ (S : Spine X) (A : Multiset X), T=S.plug (.leaf A) ∧ x∈A ∧ (q,twig y)∈S.slots

theorem pureCompanion_of_child (S : Spine X) (p : ClockLevel) (P : CompactForest X) (U : CompactTree X)
    (x y : X) (hU : U∈P.trees) (hV : twig y∈P.trees) (hUV : U≠twig y) (hx : x∈U.labels) :
    PureCompanion (S.plug (.fork p P)) x y p := by
  obtain ⟨L,R,e⟩ := CompactForest.locate_tree U P hU
  obtain ⟨S',A,he,hA⟩ := pivot_spine x U hx
  let W := S.compose (.fork p L S' R)
  refine ⟨W,A,?_,hA,?_⟩
  · rw [compose_plug]
    change S.plug (.fork p P)=S.plug (.fork p (L.append (.cons (S'.plug (.leaf A)) R)))
    rw [e,he]
  · rw [compose_slots]
    apply List.mem_append.mpr
    right
    apply List.mem_append.mpr
    left
    apply List.mem_map.mpr
    refine ⟨twig y,?_,rfl⟩
    rw [e,forestTrees_append] at hV
    rw [forestTrees_append]
    rcases List.mem_append.mp hV with hv|hv
    · exact List.mem_append_left _ hv
    · rcases List.mem_cons.mp hv with hh|hh
      · exact False.elim (hUV hh.symm)
      · exact List.mem_append_right _ hh

end Spine

namespace CompactTree

theorem pureLeaf_of_four (T : CompactTree X) (h : T.Reduced) (hn : T.labels.Nodup) (x y a b : X)
    (hx : x∈T.labels) (hs : T.labels ⊆ x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0)
    (hy : y∉T.labels) (ha : a∉T.labels) (hb : b∉T.labels) : T=twig x := by
  apply reduced_singleton h x
  apply le_antisymm _ (Multiset.singleton_le.mpr hx)
  apply (Multiset.le_iff_subset hn).mpr
  intro z hz
  have h₀ := hs hz
  simp only [mem_cons,notMem_zero,or_false] at h₀
  rcases h₀ with rfl|rfl|rfl|rfl
  · exact mem_singleton_self _
  all_goals contradiction

theorem pureCompanion_of_four (T : CompactTree X) (h : T.Reduced) (hn : T.labels.Nodup) (x y a b : X)
    (hl : T.labels=x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0) (hXY : ¬T.shareLeaf x y)
    (hd : T.sharedLevel a b≠T.sharedLevel x y) :
    Spine.PureCompanion T x y (T.sharedLevel x y) ∨ Spine.PureCompanion T y x (T.sharedLevel x y) := by
  have hx : x∈T.labels := by rw [hl]; exact mem_cons_self _ _
  have hy : y∈T.labels := by rw [hl]; exact mem_cons_of_mem (mem_cons_self _ _)
  obtain ⟨S,p,P,U,V,hT,hU,hV,hUV,hxU,hyV,hp⟩ := splitPair_fork T hn hx hy hXY
  let Q := CompactTree.fork p P
  have hQ : Q.Reduced := S.plug_reduced Q (hT ▸ h)
  have hPQ : forestLabels P≤T.labels := hT.symm ▸ S.labels_le_plug Q
  have hnP := nodup_of_le hPQ hn
  have hLU : U.labels≤T.labels := (CompactForest.label_le_of_mem_trees hU).trans hPQ
  have hLV : V.labels≤T.labels := (CompactForest.label_le_of_mem_trees hV).trans hPQ
  have hyU : y∉U.labels := fun h' => hUV (CompactForest.unique_label_child hnP hU hV h' hyV)
  have hxV : x∉V.labels := fun h' => hUV (CompactForest.unique_label_child hnP hU hV hxU h')
  have hone : (a∉U.labels ∧ b∉U.labels) ∨ (a∉V.labels ∧ b∉V.labels) := by
    by_contra! ex
    have he : (a∈U.labels ∨ b∈U.labels) ∧ (a∈V.labels ∨ b∈V.labels) := by tauto
    obtain ⟨hUa|hUb,hVa|hVb⟩ := he
    · exact hUV (CompactForest.unique_label_child hnP hU hV hUa hVa)
    · have haQ := (CompactForest.label_mem_trees P a).mpr ⟨U,hU,hUa⟩
      have hbQ := (CompactForest.label_mem_trees P b).mpr ⟨V,hV,hVb⟩
      apply hd
      rw [hp,hT,S.level_in_plug Q (hT ▸ hn) haQ hbQ]
      exact CompactForest.distinctChildren_level hnP p hU hV hUV hUa hVb
    · have haQ := (CompactForest.label_mem_trees P a).mpr ⟨V,hV,hVa⟩
      have hbQ := (CompactForest.label_mem_trees P b).mpr ⟨U,hU,hUb⟩
      apply hd
      rw [hp,hT,S.level_in_plug Q (hT ▸ hn) haQ hbQ]
      exact CompactForest.distinctChildren_level hnP p hV hU hUV.symm hVa hUb
    · exact hUV (CompactForest.unique_label_child hnP hU hV hUb hVb)
  rcases hone with ⟨haU,hbU⟩|⟨haV,hbV⟩
  · have hU₁ := CompactForest.reduced_of_mem_trees hQ.2 hU
    have e : U=twig x := pureLeaf_of_four U hU₁ (nodup_of_le hLU hn) x y a b hxU
      (hl ▸ Multiset.subset_of_le hLU) hyU haU hbU
    exact .inr (by rw [hp,hT]; exact S.pureCompanion_of_child p P V y x hV (e ▸ hU) (e ▸ hUV.symm) hyV)
  · have hV₁ := CompactForest.reduced_of_mem_trees hQ.2 hV
    have hSub : V.labels ⊆ y ::ₘ x ::ₘ a ::ₘ b ::ₘ 0 := by
      rw [cons_swap y x]
      exact hl ▸ Multiset.subset_of_le hLV
    have e : V=twig y := pureLeaf_of_four V hV₁ (nodup_of_le hLV hn) y x a b hyV hSub hxV haV hbV
    exact .inl (by rw [hp,hT]; exact S.pureCompanion_of_child p P U x y hU (e ▸ hV) (e ▸ hUV) hxU)

end CompactTree
end
end SKSharp.Heat
