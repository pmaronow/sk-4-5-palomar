module
public import HeatSmallSlots

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

open CompactTree

variable {X : Type}

theorem plug_share_of {S : Spine X} {T : CompactTree X} {x y : X} (h : T.shareLeaf x y) :
    (S.plug T).shareLeaf x y := by
  induction S with
  | hole => exact h
  | fork p L S R ih =>
    change shareLeafForest x y (L.append (.cons (S.plug T) R))
    rw [Rearranged.append_share,shareLeafForest]
    exact .inr (.inl ih)

theorem share_of_slot {l : List (NodeSlot X)} {p : ClockLevel} {U T : CompactTree X} {a b : X}
    (hU : (p,U)∈l) (h : U.shareLeaf a b) : ((ofSlots l).plug T).shareLeaf a b := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hU)
  | cons v l ih =>
    rw [show (ofSlots (v::l)).plug T = (slot v.1 v.2 .hole).plug ((ofSlots l).plug T) from rfl,slot_share]
    rcases List.mem_cons.mp hU with rfl|hU
    · exact .inr h
    · exact .inl (ih hU)

inductive PairRoles (a b x y : X) (q : ClockLevel) (l : List (NodeSlot X)) (A : Multiset X) : Prop
  | pivotA (t : ClockLevel) (hA : A=a ::ₘ {x}) (he : l.Perm [(q,twig y),(t,twig b)])
  | pivotB (t : ClockLevel) (hA : A=b ::ₘ {x}) (he : l.Perm [(q,twig y),(t,twig a)])
  | branch (u : ClockLevel) (U : CompactTree X) (hA : A={x})
      (he : l.Perm [(q,twig y),(u,U)]) (hU : U.Reduced) (hl : U.labels=a ::ₘ b ::ₘ 0) (hs : ¬U.shareLeaf a b)
  | leaves (t u : ClockLevel) (hA : A={x})
      (he : l.Perm [(q,twig y),(t,twig a),(u,twig b)])

set_option maxHeartbeats 1100000 in

theorem pairRoles (S : Spine X) (A : Multiset X) (a b x y : X) (q : ClockLevel)
    (hx : x∈A) (hy : (q,twig y)∈S.slots)
    (hRed : (S.plug (.leaf A)).Reduced) (hR : ∀ v∈S.slots,v.2.Reduced)
    (hL : (S.plug (.leaf A)).labels=x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0)
    (hS : ¬(S.plug (.leaf A)).shareLeaf a b) : PairRoles a b x y q S.slots A := by
  let l := S.slots
  obtain ⟨L,R,e⟩ := List.append_of_mem hy
  let s := L++R
  have hP : l.Perm ((q,twig y)::s) := by
    change S.slots.Perm _
    rw [e]
    exact List.perm_middle
  have hs (v : NodeSlot X) (hv : v∈s) : v.2.Reduced := hR _ (hP.mem_iff.mpr (List.mem_cons_of_mem _ hv))
  have hsum : slotsMarks l+A=x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0 := by
    rw [show slotsMarks l=S.labels from slots_labels S]
    exact (S.plug_labels (.leaf A)).symm.trans hL
  have hY : slotsMarks l = (y ::ₘ 0)+slotsMarks s := by
    change (l.map _).sum = _
    rw [(hP.map (fun v => v.2.labels)).sum_eq]
    rfl
  let B := A.erase x
  have hXA : x ::ₘ B=A := Multiset.cons_erase hx
  have hsum' : slotsMarks s+B=a ::ₘ b ::ₘ 0 := by
    rw [hY,← hXA] at hsum
    rw [cons_add,zero_add,add_cons,cons_add,cons_inj_right,cons_inj_right] at hsum
    exact hsum
  have hSub : B≤a ::ₘ b ::ₘ 0 := hsum' ▸ le_add_of_nonneg_left (zero_le (slotsMarks s))
  have hab : ¬(a∈A ∧ b∈A) := fun he => hS (plug_share_of (T := .leaf A) he)
  have hC : B.card≤1 := by
    have h₀ := Multiset.card_le_card hSub
    simp only [card_cons,card_zero] at h₀
    by_contra! hh
    have he : B=a ::ₘ b ::ₘ 0 := Multiset.eq_of_le_of_card_le hSub (by simp only [card_cons,card_zero]; omega)
    apply hab
    rw [← hXA,he]
    simp
  by_cases hB : B=0
  · have hA : A={x} := by rw [← hXA,hB]; rfl
    have hZ : slotsMarks s=a ::ₘ b ::ₘ 0 := by rwa [hB,add_zero] at hsum'
    rcases slotsMarks_two s hs hZ with ⟨u,U,hu,hU⟩|⟨t,u,he|he⟩
    · have hE : l.Perm [(q,twig y),(u,U)] := by simpa only [hu] using hP
      have hM : (u,U)∈l := hE.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
      have hN : ¬U.shareLeaf a b := by
        intro hz
        exact hS ((Rearranged.share (rearranged_slots S (.leaf A) hRed) a b).mpr (share_of_slot hM hz))
      exact .branch u U hA hE (hR _ hM) hU hN
    · exact .leaves t u hA (he ▸ hP)
    · have hp : ([(u,twig b),(t,twig a)] : List (NodeSlot X)).Perm [(t,twig a),(u,twig b)] := List.Perm.swap ..
      exact .leaves t u hA (hP.trans (he.symm ▸ hp.cons (q,twig y)))
  · obtain ⟨z,hz⟩ := Multiset.card_eq_one.mp (le_antisymm hC (Multiset.card_pos.mpr hB))
    have hm : z∈a ::ₘ b ::ₘ 0 := Multiset.mem_of_le (hz ▸ hSub) (mem_singleton_self _)
    simp only [mem_cons,notMem_zero,or_false] at hm
    rcases hm with he|he
    · subst z
      have hA : A=a ::ₘ {x} := by rw [← hXA,hz]; exact cons_swap x a 0
      have h' : slotsMarks s={b} := by
        rw [hz,add_comm] at hsum'
        change (a ::ₘ 0)+slotsMarks s=a ::ₘ b ::ₘ 0 at hsum'
        change slotsMarks s=b ::ₘ 0
        simpa only [cons_add,zero_add,cons_inj_right] using hsum'
      obtain ⟨t,ht⟩ := slotsMarks_singleton s hs b h'
      exact .pivotA t hA (ht ▸ hP)
    · subst z
      have hA : A=b ::ₘ {x} := by rw [← hXA,hz]; exact cons_swap x b 0
      have h' : slotsMarks s={a} := by
        rw [hz,add_comm,cons_swap a b] at hsum'
        change (b ::ₘ 0)+slotsMarks s=b ::ₘ a ::ₘ 0 at hsum'
        change slotsMarks s=a ::ₘ 0
        simpa only [cons_add,zero_add,cons_inj_right] using hsum'
      obtain ⟨t,ht⟩ := slotsMarks_singleton s hs a h'
      exact .pivotB t hA (ht ▸ hP)

end
end SKSharp.Heat.Spine
