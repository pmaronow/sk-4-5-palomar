module
public import ShortMixedSlotFree
public import PlacementMultiplicity
public import ShortMixedScalarDelete

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat.Placement
noncomputable section

open CompactTree
variable {X : Type}

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

mutual
  theorem sharedLevel_in_slots (x y : X) (T : CompactTree X) :
      T.sharedLevel x y ∈ insert 1 T.forkNodes := by
    cases T with
    | leaf _ => simp [sharedLevel,forkNodes]
    | fork p P =>
      have ht := sharedLevelForest_in_slots x y p P
      simpa only [sharedLevel,forkNodes] using ht
  termination_by structural T

  theorem sharedLevelForest_in_slots (x y : X) (p : ClockLevel) (P : CompactForest X) :
      sharedLevelForest x y p P ∈ insert 1 (insert p (forestForkNodes P)) := by
    cases P with
    | nil => simp [sharedLevelForest,forestForkNodes]
    | cons T P =>
      unfold sharedLevelForest
      split_ifs
      · have h := sharedLevel_in_slots x y T
        simp only [forestForkNodes,Finset.mem_insert,Finset.mem_union] at h ⊢
        tauto
      · have h := sharedLevelForest_in_slots x y p P
        simp only [forestForkNodes,Finset.mem_insert,Finset.mem_union] at h ⊢
        tauto
  termination_by structural P
end

theorem Route.slotGate_agrees (σ : Times) (hTop : σ 1=1) (u : ClockLevel) (R : Route X)
    (hu : ∀ q∈insert 1 R.tree.forkNodes, σ q=σ u → q=u) (gs : List (ClockGate X)) :
    clockGateProduct (hardClockGate (σ u)) gs (R.tree.retimeClocks σ)=
      clockGateProduct (hardClockGate u) gs R.tree := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change clockGateFactor (hardClockGate (σ u)) g (R.tree.retimeClocks σ)*
      clockGateProduct (hardClockGate (σ u)) gs (R.tree.retimeClocks σ) =
      clockGateFactor (hardClockGate u) g R.tree*clockGateProduct (hardClockGate u) gs R.tree
    rw [ih]
    unfold clockGateFactor
    rw [CompactTree.retime_shareLeaf,CompactTree.retime_sharedLevel σ hTop]
    have hEq : σ (R.tree.sharedLevel g.1 g.2.1)=σ u ↔ R.tree.sharedLevel g.1 g.2.1=u :=
      ⟨hu _ (sharedLevel_in_slots _ _ _),congrArg σ⟩
    simp only [hardClockGate,hEq]

theorem SlotsAE.eq_on_untouched {ν : Measure ClockLevel} (s : List ClockLevel) (σ : Times)
    (q : ClockLevel) (hq : q∉s) : SlotsAE ν (fun τ => τ q=σ q) s σ :=
  SlotsAE.if_invariant s σ _ rfl (fun u hu τ r he =>
    (Function.update_of_ne (show q≠u from fun eq => hq (eq.symm ▸ hu)) r τ).trans he)

theorem Route.slotGate_agrees_ae {ν : Measure ClockLevel} (hν : ∀ p,ν {p}=0)
    {a : ClockLevel} {xs : List (X×ClockLevel)} {T : CompactTree X} {R : Route X} (hR : R∈routes a xs T)
    (σ : Times) (hTop : σ 1=1) (u : ClockLevel) (h : Unused a T xs)
    (hu : u∈T.forkNodes) (ht : 1∉xs.map Prod.snd)
    (hUnique : ∀ q∈insert 1 T.forkNodes, q≠u → σ q≠σ u)
    (gs : List (ClockGate X)) :
    SlotsAE ν (fun τ => clockGateProduct (hardClockGate (σ u)) gs (R.tree.retimeClocks τ)=
      clockGateProduct (hardClockGate u) gs R.tree) R.freeSlots σ := by
  have hsub := freeSlots_sub hR
  have hOld (q : ClockLevel) (hq : q∈insert 1 T.forkNodes) : q∉R.freeSlots := by
    intro he
    have hmem := hsub.subset he
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact ht hmem
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hmem
      exact (h.2 z hz).2 hq
  have hEq := SlotsAE.forall_list (ν := ν) (insert 1 T.forkNodes).toList R.freeSlots σ (fun τ q => τ q=σ q)
    (fun z hz => SlotsAE.eq_on_untouched R.freeSlots σ z (hOld z (Finset.mem_toList.mp hz)))
  have hNew := SlotsAE.forall_list (ν := ν) R.freeSlots R.freeSlots σ (fun τ q => τ q≠σ u)
    (fun z hz => SlotsAE.avoid_fixed hν R.freeSlots σ z (σ u) hz)
  refine SlotsAE.mono R.freeSlots σ (SlotsAE.and R.freeSlots σ hEq hNew) ?_
  intro τ he
  have hSame := he.1 u (Finset.mem_toList.mpr (Finset.mem_insert_of_mem hu))
  rw [← hSame]
  apply R.slotGate_agrees τ ((he.1 1 (Finset.mem_toList.mpr (Finset.mem_insert_self _ _))).trans hTop) u
  intro q hq hVal
  by_cases hqu : q=u
  · exact hqu
  · have hq' : q∈insert 1 T.forkNodes ∨ q∈R.freeSlots := by
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact .inl (Finset.mem_insert_self _ _)
      · exact ((route_has_slot hR q).mp hq).elim Or.inr (fun h => .inl (Finset.mem_insert_of_mem h))
    rcases hq' with hq'|hq'
    · exact False.elim (hUnique q hq' hqu ((he.1 q (Finset.mem_toList.mpr hq')).symm.trans (hVal.trans hSame)))
    · exact False.elim ((he.2 q hq') (hVal.trans hSame))

end
end SKSharp.Heat.Placement
