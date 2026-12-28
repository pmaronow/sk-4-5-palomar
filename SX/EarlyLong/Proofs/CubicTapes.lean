module
public import SX.EarlyLong.Statements.Cubic
public import PlacementCombFrame
public import HeatCubicAssignment
public import HeatPhysicalPrice
public import ShortMixedSlotLimit
public import ShortMixedSlotStamp
public import UNearMaskReceipts

namespace SKSharp.EarlyLong.Proofs

open SKSharp SKSharp.Heat SKSharp.Heat.Placement SKUpper
open scoped Classical

private theorem cubic_p_mem_forks (r : SKSharp.EL.CubicRoute) :
    r.p ∈ (SKSharp.jointTree (SKSharp.EL.emptyTimes r.p)).forkNodes := by
  unfold SKSharp.jointTree
  rw [comb_forks]
  exact Or.inr rfl

private theorem cubic_fresh_ne (r : SKSharp.EL.CubicRoute) {q : ClockLevel}
    (hq : q ∈ r.R.freeSlots) : q ≠ 0 ∧ q ≠ r.p := by
  have h := freeSlots_disjoint r.unused r.placed hq
  rw [Finset.mem_insert, not_or] at h
  exact ⟨h.1, fun e => h.2 (by rw [e]; exact cubic_p_mem_forks r)⟩

private theorem cubic_list_nodup (r : SKSharp.EL.CubicRoute) : r.list.Nodup :=
  freeSlots_unique r.unused r.placed

private theorem cubic_list_length (r : SKSharp.EL.CubicRoute) : r.list.length ≤ 6 := by
  have hs := (freeSlots_sub r.placed).length_le
  have hn := congrArg List.length r.names
  rw [List.length_map, SKSharp.Heat.CompactRow.tags_card, r.card] at hn
  rw [List.length_map] at hs
  show r.R.freeSlots.length ≤ 6
  omega

private theorem cubic_atomless (s : SKSharp.EL.Site) :
    ∀ q : ClockLevel, SKUpper.freeMeasure s.D {q} = 0 :=
  fun q => SKSharp.actualFree_atomless s.clock s.transport q

private theorem cubic_pair_ae (s : SKSharp.EL.Site) (r : SKSharp.EL.CubicRoute)
    {x y : ClockLevel}
    (hx : x ∈ SKSharp.EL.cubeSlots r.p r.list)
    (hy : y ∈ SKSharp.EL.cubeSlots r.p r.list) :
    SlotsAE (SKUpper.freeMeasure s.D) (fun τ => x = y ∨ τ x ≠ τ y) r.list id := by
  by_cases hxy : x = y
  · exact SlotsAE.if_invariant r.list id (fun τ => x = y ∨ τ x ≠ τ y) (Or.inl hxy)
      (fun _ _ _ _ _ => Or.inl hxy)
  · have hmem : x ∈ r.list ∨ y ∈ r.list := by
      change x ∈ insert r.p r.list.toFinset at hx
      change y ∈ insert r.p r.list.toFinset at hy
      simp only [Finset.mem_insert, List.mem_toFinset] at hx hy
      rcases hx with hx | hx
      · rcases hy with hy | hy
        · exact False.elim (hxy (hx.trans hy.symm))
        · exact Or.inr hy
      · exact Or.inl hx
    exact SlotsAE.mono r.list id
      (SlotsAE.avoid_pair (cubic_atomless s) r.list id x y hxy hmem)
      (fun τ h => Or.inr h)

private theorem cubic_pairs_ae (s : SKSharp.EL.Site) (r : SKSharp.EL.CubicRoute) :
    SlotsAE (SKUpper.freeMeasure s.D)
      (fun τ => ∀ x ∈ (SKSharp.EL.cubeSlots r.p r.list).toList,
        ∀ y ∈ (SKSharp.EL.cubeSlots r.p r.list).toList, x = y ∨ τ x ≠ τ y)
      r.list id := by
  refine SlotsAE.forall_list (SKSharp.EL.cubeSlots r.p r.list).toList r.list id
    (fun τ x => ∀ y ∈ (SKSharp.EL.cubeSlots r.p r.list).toList, x = y ∨ τ x ≠ τ y) ?_
  intro x hx
  refine SlotsAE.forall_list (SKSharp.EL.cubeSlots r.p r.list).toList r.list id
    (fun τ y => x = y ∨ τ x ≠ τ y) ?_
  intro y hy
  exact cubic_pair_ae s r (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy)

private theorem cubic_good_ae (s : SKSharp.EL.Site) (r : SKSharp.EL.CubicRoute) :
    SlotsAE (SKUpper.freeMeasure s.D) r.good r.list id := by
  have hZ : SlotsAE (SKUpper.freeMeasure s.D) (fun τ => τ 0 = id 0) r.list id :=
    SlotsAE.eq_on_untouched r.list id 0 (fun h => (cubic_fresh_ne r h).1 rfl)
  have hP : SlotsAE (SKUpper.freeMeasure s.D) (fun τ => τ r.p = id r.p) r.list id :=
    SlotsAE.eq_on_untouched r.list id r.p (fun h => (cubic_fresh_ne r h).2 rfl)
  have hAll := SlotsAE.and r.list id hZ (SlotsAE.and r.list id hP (cubic_pairs_ae s r))
  refine SlotsAE.mono r.list id hAll ?_
  rintro τ ⟨h0, hp, hpair⟩
  show τ 0 = 0 ∧ τ r.p = r.p ∧ Set.InjOn τ (↑r.slots : Set ClockLevel)
  refine ⟨h0, hp, ?_⟩
  intro x hx y hy hxy
  have hx' : x ∈ (SKSharp.EL.cubeSlots r.p r.list).toList :=
    Finset.mem_toList.mpr (Finset.mem_coe.mp hx)
  have hy' : y ∈ (SKSharp.EL.cubeSlots r.p r.list).toList :=
    Finset.mem_toList.mpr (Finset.mem_coe.mp hy)
  exact (hpair x hx' y hy').resolve_right (fun hne => hne hxy)

public theorem CubicTapes : SKSharp.EL.CubicTapesStatement := by
  intro s r _
  exact ⟨cubic_list_nodup r, fun h => (cubic_fresh_ne r h).2 rfl,
    cubic_list_length r, cubic_good_ae s r⟩

end SKSharp.EarlyLong.Proofs
