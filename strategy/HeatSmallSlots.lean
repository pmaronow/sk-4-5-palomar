module
public import HeatPurePivot
public import HeatSlotOrder

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree

variable {X : Type}

namespace CompactTree

theorem reduced_binary (T : CompactTree X) (h : T.Reduced) {a b : X} (hab : a≠b)
    (hl : T.labels=a ::ₘ b ::ₘ 0) (hs : ¬T.shareLeaf a b) :
    Rearranged T (Spine.pairSlot (T.sharedLevel a b) a b) := by
  cases T with
  | leaf A =>
    change ¬(a∈A ∧ b∈A) at hs
    change A=a ::ₘ b ::ₘ 0 at hl
    rw [hl] at hs
    exact False.elim (hs (by simp))
  | fork q ts =>
    have hC := reducedForest_length_le_card h.2
    change forestLabels ts=_ at hl
    rw [hl] at hC
    simp only [Multiset.card_cons,Multiset.card_zero] at hC
    have ht : ts.length=2 := le_antisymm hC h.1
    cases ts with
    | nil => simp [CompactForest.length] at ht
    | cons T ts =>
      cases ts with
      | nil => simp [CompactForest.length] at ht
      | cons U ts =>
        have hZ : ts=.nil := by
          cases ts with
          | nil => rfl
          | cons V vs => simp only [CompactForest.length] at ht; omega
        subst ts
        have hc₁ : 0<T.labels.card := Multiset.card_pos.mpr (reduced_labels_ne_zero h.2.1)
        have hc₂ : 0<U.labels.card := Multiset.card_pos.mpr (reduced_labels_ne_zero h.2.2.1)
        change T.labels+(U.labels+0) = a ::ₘ b ::ₘ 0 at hl
        have hSum := congrArg Multiset.card hl
        simp only [card_add,card_zero,card_cons] at hSum
        obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp (show T.labels.card=1 by omega)
        obtain ⟨y,hy⟩ := Multiset.card_eq_one.mp (show U.labels.card=1 by omega)
        have e : x ::ₘ y ::ₘ 0 = a ::ₘ b ::ₘ 0 := by rw [hx,hy,add_zero] at hl; exact hl
        obtain ⟨he₁,he₂⟩|⟨he₁,he₂⟩ : (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
          have ex : x∈a ::ₘ b ::ₘ 0 := e ▸ mem_cons_self ..
          simp only [mem_cons,notMem_zero,or_false] at ex
          rcases ex with he|he
          · subst x
            exact .inl ⟨rfl,by simpa using e⟩
          · subst x
            rw [cons_swap a b] at e
            exact .inr ⟨rfl,by simpa using e⟩
        · rw [he₁] at hx
          rw [he₂] at hy
          rw [reduced_singleton h.2.1 _ hx,reduced_singleton h.2.2.1 _ hy]
          have he : (Spine.pairSlot q a b).sharedLevel a b=q := by
            simp [Spine.two,twig,sharedLevel,sharedLevelForest,CompactTree.labels,hab,hab.symm]
          exact he.symm ▸ Rearranged.refl _
        · rw [he₁] at hx
          rw [he₂] at hy
          rw [reduced_singleton h.2.1 _ hx,reduced_singleton h.2.2.1 _ hy]
          have he : (Spine.pairSlot q b a).sharedLevel a b=q := by
            simp [Spine.two,twig,sharedLevel,sharedLevelForest,CompactTree.labels,hab,hab.symm]
          have hswap := Rearranged.swap q .nil (.cons (twig b) .nil) (.cons (twig a) .nil) .nil
          exact he.symm ▸ hswap

end CompactTree

namespace Spine

def slotsMarks (l : List (NodeSlot X)) : Multiset X := (l.map (fun v => v.2.labels)).sum

theorem slotsMarks_append (l r : List (NodeSlot X)) : slotsMarks (l++r)=slotsMarks l+slotsMarks r := by
  rw [slotsMarks,List.map_append,List.sum_append]; rfl

theorem slotsMarks_cons (v : NodeSlot X) (l : List (NodeSlot X)) :
    slotsMarks (v::l)=v.2.labels+slotsMarks l := rfl

theorem slots_length_le_card (l : List (NodeSlot X)) (h : ∀ v∈l,v.2.Reduced) :
    l.length≤(slotsMarks l).card := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [slotsMarks_cons,Multiset.card_add,List.length_cons]
    have h₁ := Multiset.card_pos.mpr (reduced_labels_ne_zero (h v List.mem_cons_self))
    have h₂ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    omega

theorem slotsMarks_singleton (l : List (NodeSlot X)) (h : ∀ v∈l,v.2.Reduced) (x : X) (hl : slotsMarks l={x}) :
    ∃ p, l=[(p,twig x)] := by
  have hc := slots_length_le_card l h
  rw [hl,Multiset.card_singleton] at hc
  cases l with
  | nil => simp [slotsMarks] at hl
  | cons v l =>
    have he : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hc; omega)
    subst l
    have hV : v.2=twig x := reduced_singleton (h v List.mem_cons_self) x (by simpa [slotsMarks] using hl)
    exact ⟨v.1,by rw [← hV]⟩

theorem slotsMarks_two (l : List (NodeSlot X)) (h : ∀ v∈l,v.2.Reduced) {a b : X}
    (hl : slotsMarks l=a ::ₘ b ::ₘ 0) :
    (∃ p U, l=[(p,U)] ∧ U.labels=a ::ₘ b ::ₘ 0) ∨
      ∃ p q, l=[(p,twig a),(q,twig b)] ∨ l=[(q,twig b),(p,twig a)] := by
  have hc := slots_length_le_card l h
  rw [hl] at hc
  simp only [Multiset.card_cons,Multiset.card_zero] at hc
  cases l with
  | nil => simp [slotsMarks] at hl
  | cons v l =>
    cases l with
    | nil => exact .inl ⟨v.1,v.2,rfl,by simpa [slotsMarks] using hl⟩
    | cons u l =>
      have he : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hc; omega)
      subst l
      have hv := h v List.mem_cons_self
      have hu := h u (List.mem_cons_of_mem _ List.mem_cons_self)
      have hv₀ := card_pos.mpr (reduced_labels_ne_zero hv)
      have hu₀ := card_pos.mpr (reduced_labels_ne_zero hu)
      have he : v.2.labels+u.2.labels=a ::ₘ b ::ₘ 0 := by simpa [slotsMarks] using hl
      have hC := congrArg Multiset.card he
      simp only [card_add,card_cons,card_zero] at hC
      obtain ⟨x,hx⟩ := card_eq_one.mp (show v.2.labels.card=1 by omega)
      obtain ⟨y,hy⟩ := card_eq_one.mp (show u.2.labels.card=1 by omega)
      have hV := reduced_singleton hv _ hx
      have hU := reduced_singleton hu _ hy
      rw [hx,hy] at he
      have ex : x∈a ::ₘ b ::ₘ 0 := he ▸ Multiset.mem_add.mpr (.inl (mem_singleton_self _))
      simp only [mem_cons,notMem_zero,or_false] at ex
      rcases ex with hxy|hxy
      · subst x
        have hY : y=b := by simpa using he
        subst y
        exact .inr ⟨v.1,u.1,.inl (by rw [← hV,← hU])⟩
      · subst x
        rw [cons_swap a b] at he
        have hY : y=a := by simpa using he
        subst y
        exact .inr ⟨u.1,v.1,.inr (by rw [← hV,← hU])⟩

end Spine
end
end SKSharp.Heat
