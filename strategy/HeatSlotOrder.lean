module
public import HeatSlotGeometry

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

variable {X : Type}

private theorem slot_commute_at (p : ClockLevel) (U V T : CompactTree X) :
    Rearranged ((ofSlots [(p,U),(p,V)]).plug T) ((ofSlots [(p,V),(p,U)]).plug T) := by
  let L : CompactForest X := .cons T .nil
  let A : CompactForest X := .cons U .nil
  let B : CompactForest X := .cons V .nil
  have first : Rearranged ((ofSlots [(p,U),(p,V)]).plug T) (.fork p (L.append (B.append A))) :=
    Rearranged.flat p .nil (L.append B) A
  have second : Rearranged ((ofSlots [(p,V),(p,U)]).plug T) (.fork p (L.append (A.append B))) :=
    Rearranged.flat p .nil (L.append A) B
  have h : Rearranged (.fork p (L.append (B.append A))) (.fork p (L.append (A.append B))) := by
    simpa only [CompactForest.append_nil] using Rearranged.swap p L B A .nil
  exact first.trans (h.trans second.symm)

theorem move_sameClock (v : NodeSlot X) (l r : List (NodeSlot X)) (T : CompactTree X)
    (h : ∀ u∈l, u.1=v.1) :
    Rearranged ((ofSlots (l++v::r)).plug T) ((ofSlots (v::(l++r))).plug T) := by
  induction l with
  | nil => exact .refl _
  | cons u l ih =>
    have hu := h u List.mem_cons_self
    have hrest := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have hl := hrest.spine (slot u.1 u.2 .hole)
    refine hl.trans ?_
    have he := slot_commute_at v.1 u.2 v.2 ((ofSlots (l++r)).plug T)
    simpa only [List.cons_append,ofSlots,plug,CompactForest.append,hu] using he

theorem rearranged_ofSlots_perm {l m : List (NodeSlot X)} (h : l.Perm m)
    (hl : l.Pairwise (fun u v => u.1≤v.1)) (hm : m.Pairwise (fun u v => u.1≤v.1)) (T : CompactTree X) :
    Rearranged ((ofSlots l).plug T) ((ofSlots m).plug T) := by
  induction l generalizing m with
  | nil =>
    have h' := List.perm_nil.mp h.symm
    subst m
    exact .refl _
  | cons v l ih =>
    have hv : v∈m := h.mem_iff.mp List.mem_cons_self
    obtain ⟨L,R,e⟩ := List.append_of_mem hv
    subst m
    have hR := List.pairwise_append.mp hm
    have hSame (u : NodeSlot X) (hu : u ∈ L) : u.1=v.1 := by
      have h₁ : u.1≤v.1 := hR.2.2 _ hu _ List.mem_cons_self
      have h' : u∈v::l := h.mem_iff.mpr (List.mem_append_left _ hu)
      rcases List.mem_cons.mp h' with rfl|h'
      · rfl
      · exact le_antisymm h₁ ((List.pairwise_cons.mp hl).1 _ h')
    have hh : l.Perm (L++R) := (h.trans List.perm_middle).cons_inv
    have hp : (L++R).Pairwise (fun u v : NodeSlot X => u.1≤v.1) := by
      apply List.pairwise_append.mpr
      exact ⟨hR.1,(List.pairwise_cons.mp hR.2.1).2,
        fun u hu w hw => hR.2.2 _ hu _ (List.mem_cons_of_mem _ hw)⟩
    exact ((ih hh (List.pairwise_cons.mp hl).2 hp).spine (slot v.1 v.2 .hole)).trans
      (move_sameClock v L R T hSame).symm

end
end SKSharp.Heat.Spine
